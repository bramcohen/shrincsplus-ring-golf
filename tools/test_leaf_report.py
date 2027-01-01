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

    def test_source_names(self):
        self.assertEqual(report.source_names("""
namespace A.B
/- -- /- nested -/
theorem hidden : True := by trivial
-/
-- theorem misleading
def text := "
theorem fake"
section
@[simp] protected theorem go : True := by trivial
end
end A.B
lemma C.done : True := by trivial
"""), ["A.B.text", "A.B.go", "C.done"])

    def test_recorded_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", *args], cwd=root, text=True).strip()
            git("init", "-q")
            (root / "src").mkdir()
            source = root / "src" / "Fixture.lean"
            source.write_text("theorem before : True := by trivial")
            git("add", "src")
            sha = git("write-tree")
            source.write_text("theorem after : True := by trivial")
            checklist = root / "list.toml"
            checklist.write_text("".join(
                f'[[leaf]]\nid="{name}"\nmodule="{module}"\ntheorem="{name}"\nsha="{sha}"\n'
                for module, name in [("Fixture", "before"), ("Fixture", "after"), ("Gone", "x")]))
            run = subprocess.run([sys.executable, "-I", "-B", report.__file__,
                                  "--check-names", str(checklist)], cwd=root,
                                 text=True, capture_output=True)
            self.assertEqual(run.returncode, 1, run.stderr)
            self.assertEqual(run.stdout.splitlines(), [
                f"after\t{sha}\tFixture\tafter\tmissing declaration",
                f"x\t{sha}\tGone\tx\tmissing module"])

    def test_times(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "MANIFEST.tsv").write_text("module\tstate\ttrace\n" + "".join(
                f"{m}\tbuild\tmatch\n" for m in "ABCD"))
            for m in "ABCD":
                (root / f"{m}.trace").write_text("stale" if m == "C" else "match")
                (root / f"{m}.log").write_text("4.0 real 2.1 user 0.2 sys")
            (root / "A.log").write_text(
                "User time (seconds): 2.0\nSystem time (seconds): 1.5\n"
                "Elapsed (wall clock) time (h:mm:ss or m:ss): 1:01.50\nExit status: 0\n")
            self.assertEqual(report.module_times(root, {"D": "failed"}),
                             {"A": ("3.50", "61.50"), "B": ("2.30", "4.00")})

    def test_disabled_checks_and_nested_links(self):
        for flag in ("debug.byAsSorry", "debug.skipKernelTC"):
            self.assertTrue(report.FAST.search(f"-D{flag}=true"))
            self.assertFalse(report.FAST.search(f"-D{flag}=false"))
            self.assertTrue(report.FAST.search(f'"{flag}": true'))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sub = root / "job"
            sub.mkdir()
            (sub / "nested").symlink_to(root)
            with self.assertRaises(ValueError):
                report.log_evidence(sub)
            (sub / "nested").unlink()
            (sub / "A.trace").symlink_to(root / "outside")
            with self.assertRaises(ValueError):
                report.module_times(sub, {})
