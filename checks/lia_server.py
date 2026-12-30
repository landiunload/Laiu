"""Launch the Laiu course on loopback. A private Ollama process starts only on demand."""
import argparse
import contextlib
import http.client
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
import select
from pathlib import Path
import shutil
import socket
import subprocess
import threading
import time
from urllib.parse import unquote, urlsplit
import webbrowser

HOST = "127.0.0.1"
ROOT = Path(__file__).resolve().parents[1] / "docs"
MODEL = "qwen3.5:4b"
MIME = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8",
        ".css": "text/css; charset=utf-8", ".ttf": "font/ttf", ".svg": "image/svg+xml",
        ".json": "application/json", ".png": "image/png"}
LIMIT = 32768


def record(*keys):
    return {"type": "object", "properties": {k: {"type": "string"} for k in keys},
            "required": list(keys), "additionalProperties": False}


FRAME = record("subject", "verb", "object", "mood")
FRAME["properties"]["mood"]["enum"] = ["say", "deny", "ask", "why"]
SCHEMAS = {
    "frames": {"type": "object", "properties": {"frames": {"type": "array", "minItems": 1,
               "maxItems": 3, "items": FRAME}},
               "required": ["frames"], "additionalProperties": False},
}


def request_body(raw):
    obj = json.loads(raw.decode("utf-8"))
    if (type(obj) is not dict or set(obj) != {"prompt", "phase"} or
            not isinstance(obj["prompt"], str) or not 1 <= len(obj["prompt"]) <= 18000 or
            not isinstance(obj["phase"], str) or obj["phase"] not in SCHEMAS):
        raise ValueError("Invalid request")
    return {"model": MODEL, "messages": [{"role": "user", "content": obj["prompt"]}],
            "stream": False, "think": False, "format": SCHEMAS[obj["phase"]],
            "keep_alive": "75s", "options": {"num_ctx": 3072, "num_predict": 180,
            "num_thread": 2, "num_gpu": 0, "temperature": .25, "seed": 101}}


class ClientLeft(OSError):
    """The page cancelled a request. Closing /api/chat also releases generation."""


def await_reply(upstream, client, timeout=100):
    # /api/chat is non-streaming. While it is still thinking, watch the
    # one-request browser connection too, without keeping a polling thread.
    ready, _, _ = select.select([client, upstream], [], [], timeout)
    if client in ready:
        raise ClientLeft()
    if upstream not in ready:
        raise TimeoutError("Local model timed out")


class Engine:
    """Never reconfigure a running model server, install a model or call a cloud provider."""
    def __init__(self):
        self.process = None
        self.lock = threading.Lock()
        self.stopped = threading.Event()

    def start(self):
        if self.stopped.is_set():
            raise OSError("Closed")
        if self.process and self.process.poll() is None:
            return
        binary = shutil.which("ollama")
        if not binary:
            raise OSError("Ollama not installed")
        with socket.socket() as sock:
            sock.bind((HOST, 0))
            self.port = sock.getsockname()[1]
        env = dict(os.environ, OLLAMA_HOST=f"{HOST}:{self.port}", OLLAMA_NO_CLOUD="1",
                   OLLAMA_NUM_PARALLEL="1", OLLAMA_MAX_LOADED_MODELS="1",
                   OLLAMA_KEEP_ALIVE="75s", OLLAMA_ORIGINS="")
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0) | getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0)
        self.process = subprocess.Popen([binary, "serve"], stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env, creationflags=flags)
        for _ in range(60):
            if self.process.poll() is not None or self.stopped.wait(.15):
                raise OSError("Ollama stopped")
            try:
                with socket.create_connection((HOST, self.port), timeout=.25):
                    return
            except OSError:
                continue
        self.process.terminate()
        raise OSError("No local Ollama")

    def __call__(self, body, client):
        self.start()
        with contextlib.closing(http.client.HTTPConnection(HOST, self.port, timeout=100)) as conn:
            conn.request("POST", "/api/chat", json.dumps(body).encode(), {"Content-Type": "application/json"})
            await_reply(conn.sock, client)
            with conn.getresponse() as res:
                if res.status != 200:
                    raise OSError("Local model not ready")
                result = json.loads(res.read(LIMIT))
                if not isinstance(result, dict) or not result.get("done") or result.get("done_reason") == "length":
                    raise ValueError("Incomplete response")
                return json.loads(result["message"]["content"])

    def close(self):
        self.stopped.set()
        if self.process and self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(4)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


class Page(BaseHTTPRequestHandler):
    def log_message(self, *_):
        pass

    def setup(self):
        super().setup()
        self.connection.settimeout(12)

    def send(self, code, data=b"", mime="application/json"):
        self.send_response(code)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if data:
            self.wfile.write(data)

    def do_GET(self):
        if self.headers.get("Host") != self.server.authority:
            return self.send(403)
        name = unquote(urlsplit(self.path).path.removeprefix("/")) or "Лия.html"
        path = ROOT / name
        if (name not in self.server.assets or path.suffix not in MIME or
                path.resolve() != path or not path.is_relative_to(ROOT) or not path.is_file()):
            return self.send(404)
        self.server.touched = time.monotonic()
        self.send(200, path.read_bytes(), MIME[path.suffix])

    def do_POST(self):
        if (self.path != "/lia/chat" or self.headers.get("Host") != self.server.authority or
                self.headers.get("Origin") != "http://" + self.server.authority):
            return self.send(403)
        if self.headers.get_content_type() != "application/json" or "Transfer-Encoding" in self.headers:
            return self.send(415)
        length = self.headers.get("Content-Length", "")
        if not length.isascii() or not length.isdigit() or len(length)>5 or not 1 <= int(length) <= LIMIT:
            return self.send(413)
        try:
            body = request_body(self.rfile.read(int(length)))
        except (ValueError, RecursionError):
            return self.send(400)
        engine = self.server.engine
        if not engine.lock.acquire(blocking=False):
            return self.send(429)
        self.server.touched = time.monotonic()
        try:
            data = json.dumps(engine(body, self.connection), ensure_ascii=False).encode()
        except ClientLeft:
            return
        except (OSError, ValueError, KeyError, TypeError, RecursionError, http.client.HTTPException):
            return self.send(503)
        finally:
            engine.lock.release()
        self.send(200, data)


def serve(engine):
    server = ThreadingHTTPServer((HOST, 0), Page)
    server.authority = f"{HOST}:{server.server_port}"
    server.assets = set(json.loads((ROOT / "manifest.json").read_bytes())["sha256"])
    server.engine = engine
    server.touched = time.monotonic()
    server.timeout = 1
    return server


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lang", choices=["ru", "en"], default="ru")
    parser.add_argument("--no-browser", action="store_true")
    args = parser.parse_args()
    with contextlib.closing(Engine()) as engine, serve(engine) as server:
        url = f"http://{server.authority}/?lang={args.lang}"
        print("Laiu ·", url, "· Ctrl+C", flush=True)
        if not args.no_browser:
            webbrowser.open(url)
        try:
            while time.monotonic() - server.touched < 60 * 60:
                server.handle_request()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
