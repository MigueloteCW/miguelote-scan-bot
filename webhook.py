"""HTTPS terminates at hosting proxy. No public administrative endpoints."""
import hmac
import json
import os
import re
import sqlite3
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from bot import Bot, DataError, DeliveryRetryError, Scanner, Store, fetch

MAX_BODY = 64 * 1024


def private_command(payload):
    """Solo comandos sin acceso al mercado ni al estado de la ficha."""
    msg = payload.get('message')
    if not isinstance(msg, dict) or payload.get('callback_query'):
        return ''
    chat, text = msg.get('chat'), msg.get('text')
    if not isinstance(chat, dict) or chat.get('type') != 'private' or not isinstance(text, str):
        return ''
    cmd = text.strip().split(maxsplit=1)
    if not cmd:
        return ''
    name = cmd[0].partition('@')[0].lower()
    return name if name in ('/start', '/miid', '/help') else ''


class WebhookApp:
    def __init__(self, token, secret, db_path, allowed=None, gmgn=False):
        if not re.fullmatch(r'[A-Za-z0-9_-]{32,256}', secret):
            raise ValueError('WEBHOOK_SECRET debe tener 32–256 caracteres seguros.')
        self.token, self.secret, self.db_path = token, secret, db_path
        self.allowed, self.gmgn = allowed, gmgn
        self.lock = threading.Lock()
        self.command_lock = threading.Lock()
        # Los dos manejadores comparten la deduplicación, nunca el estado del escáner.
        self.state_lock = threading.Lock()
        self.in_flight = set()
        self.command_bot = None
        self.cache = {}
        self.last_request = {}
        self.gmgn_blocked_until = 0
        self.store = None
        self.scanner = None
        self.bot = None
        self.next_prune = 0

    def _begin(self, uid, command):
        # Nunca se mantiene este bloqueo durante una consulta de red.
        with self.state_lock:
            if uid in self.in_flight:
                return 503, None
            if self.store is None:
                store = Store(self.db_path)
                store.db.execute('CREATE TABLE IF NOT EXISTS handled_updates (id INTEGER PRIMARY KEY, handled REAL)')
                self.store = store
            with self.store.lock:
                if self.store.db.execute('SELECT 1 FROM handled_updates WHERE id=?', (uid,)).fetchone():
                    return 200, None
                if time.monotonic() >= self.next_prune:
                    self.store.prune()
                    self.store.db.execute('DELETE FROM handled_updates WHERE handled < ?', (time.time() - 7 * 86400,))
                    self.store.db.commit()
                    self.next_prune = time.monotonic() + 86400
            if command:
                if self.command_bot is None:
                    self.command_bot = Bot(self.token, Scanner(self.store), self.allowed)
                worker = self.command_bot
            else:
                if self.bot is None:
                    self.scanner = Scanner(self.store, gmgn=self.gmgn)
                    self.scanner.cache = self.cache
                    self.bot = Bot(self.token, self.scanner, self.allowed)
                    self.bot.last_request = self.last_request
                worker = self.bot
            self.in_flight.add(uid)
            return None, worker

    def process(self, payload, secret):
        if not isinstance(secret, str) or not secret.isascii() or not hmac.compare_digest(secret, self.secret):
            return 403
        if not isinstance(payload, dict) or type(payload.get('update_id')) is not int:
            return 400
        command = private_command(payload)
        uid = payload['update_id']
        received = time.time()
        gate = self.command_lock if command else self.lock
        if not gate.acquire(timeout=1):
            print('Telegram · ocupado, se solicita reintento.', flush=True)
            return 503  # Telegram retries; do not acknowledge dropped updates.
        worker = None
        try:
            status, worker = self._begin(uid, command)
            if status is not None:
                return status
            msg = payload.get('message')
            sent_at = msg.get('date') if isinstance(msg, dict) else None
            if type(sent_at) is int:
                delay = max(0, int(received) - sent_at)
                if command or delay >= 5:
                    print(f'Telegram · {command or "mensaje"} · recibido con {delay} s de espera.', flush=True)
            worker.handle(payload)
            with self.store.lock:
                self.store.db.execute('INSERT INTO handled_updates VALUES (?,?)', (uid, time.time()))
                self.store.db.commit()
            return 200
        except DeliveryRetryError:
            return 503  # The exact delivery and retry deadline are persisted; Telegram retries.
        except (DataError, sqlite3.Error, ValueError, TypeError, KeyError):
            print('Consulta no completada; Telegram puede reintentar.', flush=True)
            return 503
        finally:
            if worker is not None:
                with self.state_lock:
                    self.in_flight.discard(uid)
            if not command and self.bot is not None:
                self.gmgn_blocked_until = self.scanner.gmgn_blocked_until
                self.cache = self.scanner.cache
                self.last_request = self.bot.last_request
            gate.release()


def make_handler(app):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass  # Do not log paths, headers, bodies or credentials.

        def reply(self, status, body=b''):
            self.send_response(status)
            self.send_header('Content-Type', 'text/plain; charset=utf-8')
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            try:
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError):
                pass

        def do_GET(self):
            self.reply(200, b'Veraz Telegram service') if self.path == '/health' else self.reply(404)

        def do_POST(self):
            if self.path != '/telegram':
                return self.reply(404)
            secret = self.headers.get('X-Telegram-Bot-Api-Secret-Token', '')
            if not secret.isascii() or not hmac.compare_digest(secret, app.secret):
                return self.reply(403)
            try:
                length = int(self.headers.get('Content-Length', '0'))
                if length <= 0 or length > MAX_BODY:
                    return self.reply(413)
                self.connection.settimeout(10)
                payload = json.loads(self.rfile.read(length))
            except (ValueError, OSError):
                return self.reply(400)
            self.reply(app.process(payload, secret))
    return Handler


def main():
    token = os.environ.get('TELEGRAM_BOT_TOKEN', '')
    if not re.fullmatch(r'\d+:[A-Za-z0-9_-]+', token):
        raise SystemExit('Configura TELEGRAM_BOT_TOKEN en los secretos del alojamiento.')
    secret = os.environ.get('WEBHOOK_SECRET', '')
    allowed = {int(x.strip()) for x in os.environ.get('ALLOWED_CHAT_IDS', '').split(',') if x.strip()}
    app = WebhookApp(token, secret, os.environ.get('BOT_DB', '/tmp/veraz.sqlite3'),
                     allowed, os.environ.get('ENABLE_GMGN') == '1')
    public_url = os.environ.get('RENDER_EXTERNAL_URL', '').rstrip('/')
    if public_url:
        if not public_url.startswith('https://'):
            raise SystemExit('La URL pública debe usar HTTPS.')
        result = fetch(f'https://api.telegram.org/bot{token}/setWebhook', {
            'url': public_url + '/telegram', 'secret_token': secret,
            'allowed_updates': ['message', 'callback_query'], 'max_connections': 2,
            'drop_pending_updates': False})
        if not result.get('ok'):
            raise SystemExit('No se pudo registrar el webhook en Telegram.')
    server = ThreadingHTTPServer(('0.0.0.0', int(os.environ.get('PORT', '10000'))), make_handler(app))
    print('Servicio webhook listo.', flush=True)
    server.serve_forever()

if __name__ == '__main__':
    main()
