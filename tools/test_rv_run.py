"""Exercise the RV64 HASH answer function without building any Lean images."""

import hashlib
import json
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


@unittest.skipUnless(shutil.which("c++"), "needs a C++17 compiler")
class HashOracle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        root = Path(temp.name)
        exe = root / "rv-run"
        source = Path(__file__).with_name("rv-run.cpp")
        libs = [] if sys.platform == "darwin" else ["-lcrypto"]
        subprocess.run(["c++", "-std=c++17", source, "-o", exe, *libs], check=True)
        code, data = root / "code", root / "data"
        # HASH memory at 0 with lengths 64, 128, 64. Keep the first
        # two answers beyond the input, then write the last at PK (32).
        def li(reg, value):
            return value << 20 | reg << 7 | 0x13

        ecall = 0x73
        code.write_bytes(struct.pack("<10I", li(12, 128), li(11, 64), ecall,
                                     li(11, 128), ecall, li(12, 32), li(11, 64),
                                     ecall, li(5, 1), ecall))
        data.write_bytes(b"")
        cls.command = [exe, "keygen", code, data]
        cls.log, cls.pk = root / "hashes", root / "pk"

    def test_answers_and_charges(self):
        for seed in (b"", bytes(32), bytes(range(32)), bytes(reversed(range(32)))):
            with self.subTest(seed=seed.hex()):
                options = ["--oracle-seed", seed.hex().upper()] if seed else []
                result = json.loads(subprocess.check_output(
                    [*self.command, "--hash-log", self.log, "--out", self.pk, *options]))
                self.assertEqual(result["reason"], "success")
                self.assertEqual(result["hash_calls"], 3)
                self.assertEqual(result["compressions"], 4)
                self.assertEqual(result["cycles"], 7 + 130 * 4)
                rows = self.log.read_text().splitlines()
                self.assertEqual(len(rows), 3)
                for row, size in zip(rows, (64, 128, 64)):
                    query = bytes(range(32)) + bytes(size - 32)
                    answer = hashlib.sha256(seed + query).digest()
                    self.assertEqual(row.split()[-2:], [query.hex(), answer.hex()])
                self.assertEqual(self.pk.read_bytes(), answer[:16])
                self.assertEqual(result["output_sha256"], hashlib.sha256(answer[:16]).hexdigest())

    def test_seed_syntax(self):
        for seed in (None, "", "0"*63, "0"*65, "g"*64, "0x" + "0"*62, " " + "0"*63,
                     "@" + str(self.command[2])):
            with self.subTest(seed=seed):
                value = [] if seed is None else [seed]
                r = subprocess.run([*self.command, "--oracle-seed", *value],
                                   capture_output=True, text=True)
                self.assertEqual(r.returncode, 2)
                self.assertIn("--oracle-seed", r.stderr)


if __name__ == "__main__":
    unittest.main()
