import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import leaf_report as report


class LeafReport(unittest.TestCase):
    def test_classifier(self):
        for names, axioms, fast, expected in [
            ([], [], False, "import-only"),
            (["A.x", "B.x"], [], False, "failed"),
            (["x"], ["other"], False, "failed"),
            (["x"], ["sorryAx"], True, "sorry"),
            (["x"], list(report.ALLOWED), False, "compiled"),
            (["x"], [], True, "failed"),
        ]:
            self.assertEqual(report.classify(names, axioms, fast)[0], expected)

    @unittest.skipUnless(shutil.which("lean"), "requires pinned Lean")
    def test_real_artifact(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "Example.lean"
            src.write_text("namespace Demo\ntheorem good : True := by trivial\n"
                           "theorem second : True := good\nend Demo\n")
            checklist = root / "checklist.toml"
            checklist.write_text("".join(
                f'[[leaf]]\nid="{name}"\nmodule="Example"\ntheorem="{name}"\n'
                for name in ("good", "Demo.second", "Nat.add_comm")))
            for fast in (False, True):
                opts = ["-Ddebug.byAsSorry=true"] if fast else []
                subprocess.run(["lean", *opts, "-R", tmp, "-o", str(src.with_suffix(".olean")),
                                str(src)], check=True)
                (root / "build.log").write_text(" ".join(opts))
                run = subprocess.run([sys.executable, "-I", "-B", report.__file__,
                                      str(checklist), tmp], text=True, capture_output=True)
                self.assertEqual(run.returncode, 1, run.stderr)
                rows = [line.split("\t")[1] for line in run.stdout.splitlines()]
                self.assertEqual(rows, ["sorry" if fast else "compiled"] * 2 +
                                 ["import-only"], run.stderr)

    def test_logs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "build.log").write_text(
                "probe, imports only, not compiled: A\nB rc 1\nC rc 0\n-Ddebug.byAsSorry=true\n")
            (root / "D.log").write_text("Exit status: 2\n")
            fast, blocked = report.log_evidence(root)
            self.assertTrue(fast)
            self.assertEqual({k: v[0] for k, v in blocked.items()},
                             {"A": "import-only", "B": "failed", "D": "failed"})
