"""Check local import cycles and restored table dependencies."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class BuildableTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.src = root / "src"
        self.src.mkdir()
        (root / "tables").mkdir()
        (root / "tables/EXCLUDED.csv").write_text("module\nTable\nData\n")
        (root / "tools").mkdir()
        for name in ("build.py", "buildable.py"):
            shutil.copyfile(Path(__file__).with_name(name), root / "tools" / name)
        self.cmd = [sys.executable, "-B", root / "tools/buildable.py"]

    def test_cycle_with_excluded_table_is_not_buildable(self):
        (self.src / "A.lean").write_text("import B\nimport Table\n")
        (self.src / "B.lean").write_text("import C\n")
        (self.src / "C.lean").write_text("import A\n")
        result = subprocess.run([*self.cmd, "--all", "--summary"], text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertRegex(result.stderr, r"import cycle: (A -> B -> C -> A|B -> C -> A -> B|C -> A -> B -> C)")
        self.assertEqual(result.stdout, "")

    def test_missing_local_imports_are_not_zero_table_blockers(self):
        (self.src / "Uniform2754Roots.lean").write_text(
            "import MissingOnly\nimport Both\nimport Table\nimport Complete\n")
        (self.src / "MissingOnly.lean").write_text("import Gap\n")
        (self.src / "Both.lean").write_text("import MissingOnly\nimport Data\n")
        (self.src / "Complete.lean").write_text("import Std\n")
        roots = subprocess.check_output([*self.cmd, "--roots"], text=True)
        self.assertIn("MissingOnly: missing local imports", roots)
        self.assertIn("Both: table-blocked (1 tables); missing local imports", roots)
        summary = json.loads(subprocess.check_output([*self.cmd, "--json"]))
        self.assertEqual(summary["roots_missing_only"], 1)
        self.assertEqual(summary["roots_table_blocked"], 1)
        self.assertEqual(summary["roots_absent"], 1)
        self.assertEqual(summary["roots_buildable"], 1)

    def test_restored_table_follows_its_own_imports(self):
        def buildable():
            return subprocess.check_output([*self.cmd, "--all"], text=True).split()

        src = self.src
        (src / "Root.lean").write_text("import Table\n")
        self.assertEqual(buildable(), [])
        (src / "Table.lean").write_text("import Data\n")
        self.assertEqual(buildable(), [])
        (src / "Data.lean").write_text("import Lean\n")
        self.assertEqual(buildable(), ["Data", "Root", "Table"])
