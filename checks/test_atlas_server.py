"""Compare the embedded Atlas against a loopback server on an ephemeral port."""

from pathlib import Path
import subprocess
import unittest


class AtlasServer(unittest.TestCase):
    def test_check(self):
        subprocess.run(["node", str(Path(__file__).with_name("atlas_server.mjs"))],
                       check=True, timeout=15)
