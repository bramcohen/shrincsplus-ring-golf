"""Check import precedence when a contributor regenerates an excluded table locally."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class BuildableTest(unittest.TestCase):
    def test_restored_table_follows_its_own_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "src"
            src.mkdir()
            (root / "tables").mkdir()
            (root / "tables/EXCLUDED.csv").write_text("module\nTable\nData\n")
            (root / "tools").mkdir()
            for name in ("build.py", "buildable.py"):
                shutil.copyfile(Path(__file__).with_name(name), root / "tools" / name)
            cmd = [sys.executable, "-B", root / "tools/buildable.py", "--all"]

            def buildable():
                return subprocess.check_output(cmd, text=True).split()

            (src / "Root.lean").write_text("import Table\n")
            self.assertEqual(buildable(), [])
            (src / "Table.lean").write_text("import Data\n")
            self.assertEqual(buildable(), [])
            (src / "Data.lean").write_text("import Lean\n")
            self.assertEqual(buildable(), ["Data", "Root", "Table"])
