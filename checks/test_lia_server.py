"""Exercise the local bridge without running or downloading a language model."""
import http.client
import json
import socket
import threading
import unittest

import lia_server as bridge


class Fixture:
    def __init__(self):
        self.lock = threading.Lock()
        self.requests = []

    def __call__(self, request, client):
        self.requests.append(request)
        return {"reaction": "other", "quality": "small",
                "frames": [{"subject": "I", "verb": "love", "object": "music", "mood": "say"}]}


class Bridge(unittest.TestCase):
    def setUp(self):
        self.engine = Fixture()
        self.site = bridge.serve(self.engine)
        worker = threading.Thread(target=self.site.serve_forever, kwargs={"poll_interval": .025})
        worker.start()
        self.addCleanup(self.site.server_close)
        self.addCleanup(worker.join)
        self.addCleanup(self.site.shutdown)
        self.json = {"Content-Type": "application/json", "Origin": "http://" + self.site.authority}

    def call(self, method="POST", path="/lia/chat", body=None, headers=None):
        # A browser GET sends no JSON. Leaving a POST body unread on GET
        # can reset the socket before a large page finishes arriving.
        if method == "POST" and body is None:
            body = b'{"phase":"frames","prompt":"Talk about the moon"}'
        client = http.client.HTTPConnection(self.site.authority, timeout=5)
        try:
            client.request(method, path, body=body, headers=self.json if headers is None else headers)
            with client.getresponse() as res:
                return res.status, res.read()
        finally:
            client.close()

    def test_only_listed_assets(self):
        status, page = self.call("GET", "/?lang=en")
        self.assertEqual(status, 200)
        self.assertEqual(page, (bridge.ROOT / "Лия.html").read_bytes())
        for path in ("/book.local.js", "/.git/config", "/%2E%2E/README.md", "/lia/chat"):
            self.assertEqual(self.call("GET", path)[0], 404)
        self.assertEqual(self.call("GET", "/", headers={"Host": "not-local.invalid"})[0], 403)
        self.assertFalse(self.engine.requests)

    def test_no_remote_or_user_selected_backend(self):
        self.assertEqual(self.call(headers=self.json | {"Origin": "https://example.com"})[0], 403)
        self.assertEqual(self.call(headers={"Content-Type": "application/json"})[0], 403)
        self.assertEqual(self.call(headers=self.json | {"Content-Type": "audio/webm"})[0], 415)
        self.assertEqual(self.call(body=b"x" * (bridge.LIMIT + 1))[0], 413)
        for mistake in (b"[]", b"{", b'{"prompt": 1, "phase":"frames"}', b'{"phase":"missing","prompt":"ok"}',
                        b'{"prompt":"a","model":"other","phase":"lines"}'):
            self.assertEqual(self.call(body=mistake)[0], 400)
        with self.engine.lock:
            self.assertEqual(self.call()[0], 429)
        self.assertFalse(self.engine.requests)

    def test_disconnect_and_model_timeout(self):
        upstream, model = socket.socketpair()
        client, browser = socket.socketpair()
        for sock in (upstream, model, client, browser):
            self.addCleanup(sock.close)
        with self.assertRaises(TimeoutError):
            bridge.await_reply(upstream, client, .01)
        model.sendall(b"ok")
        bridge.await_reply(upstream, client, 1)
        self.assertEqual(upstream.recv(2), b"ok")
        browser.close()
        with self.assertRaises(bridge.ClientLeft):
            bridge.await_reply(upstream, client, 1)

    def test_only_on_explicit_request(self):
        status, reply = self.call()
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(reply)["frames"][0]["object"], "music")
        req, = self.engine.requests
        self.assertEqual(req["format"], bridge.SCHEMAS["frames"])
        self.assertEqual(req["options"]["num_gpu"], 0)
        self.assertEqual(req["model"], bridge.MODEL)
        self.assertFalse(req["stream"])
