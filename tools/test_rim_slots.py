"""Check the public, standard-library-only path to the rim proofs."""
import csv
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class RimSlotsTest(unittest.TestCase):
    def test_generate_only_missing_modules_without_numpy_or_an_alphabet_file(self):
        generators = ROOT / "generators"
        manifest = (generators / "warm_trace_books.sha256").read_text().splitlines()
        with (ROOT / "tables/EXCLUDED.csv").open(newline="") as f:
            excluded = {row["module"] + ".lean" for row in csv.DictReader(f)}
        expected = excluded & {line.split()[1] for line in manifest}
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "slots"
            cmd = [sys.executable, "-B", "-S", generators / "Uniform2754ChainRimBatch.py",
                   "--lean-slots", target]
            subprocess.run(cmd, cwd=tmp, check=True)
            self.assertEqual({p.name for p in target.iterdir()}, expected)
            self.assertEqual(len(expected), 38)

            # A second run must not overwrite a contributor's local proof edits.
            proof = target / min(expected)
            proof.write_text("-- local change\n")
            result = subprocess.run(cmd, cwd=tmp, capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(proof.read_text(), "-- local change\n")
