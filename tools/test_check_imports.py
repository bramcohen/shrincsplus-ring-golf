"""Exercise the all-source import inventory without Lean or external packages."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


class ImportInventoryTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for directory in ("src/Sub", "tables", "tools"):
            (self.root / directory).mkdir(parents=True)
        for name in ("build.py", "check_imports.py"):
            shutil.copyfile(Path(__file__).with_name(name), self.root / "tools" / name)
        self.allowed = self.root / "tools/missing_imports.txt"
        self.allowed.write_text("Gap\n")
        (self.root / "tables/EXCLUDED.csv").write_text("module\nKnown\nUnused\n")
        (self.root / "src/Root.lean").write_text(
            "import Sub.Node\nimport Known\nimport Mathlib.Data.Nat.Basic\nimport Gap\n"
        )
        self.node = self.root / "src/Sub/Node.lean"
        self.node.write_text("/- import Ignored -/\npublic import Gap\nimport Std\n")

    def check(self, *args):
        return subprocess.run(
            [sys.executable, "-B", self.root / "tools/check_imports.py", *args],
            text=True, capture_output=True,
        )

    def test_counts_direct_references_and_reports_unused_without_failing(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("6 imports in 2 files", result.stdout)
        self.assertIn("2 unresolved imports in 2 files (1 distinct names)", result.stdout)
        self.assertIn("Gap: Root, Sub.Node", result.stdout)
        self.assertIn("Unimported exclusions (1):\nUnused\n", result.stdout)

    def test_comments_between_header_tokens_do_not_hide_later_imports(self):
        self.node.write_text(
            "module\npublic /- nested /- import False -/ -/ import -- line\n Gap\n"
            "import /- comment -/ all /- comment -/ Other\nimport Last\n"
            'def exampleText := "import Ignored"\n'
        )
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("Gap: Root, Sub.Node", result.stdout)
        self.assertIn("new unresolved imports: Last, Other", result.stderr)

    def test_quoted_components_and_primes_resolve_to_the_actual_files(self):
        (self.root / "src/Other'.lean").write_text("import Std\n")
        (self.root / "src/Extra.lean").write_text(
            "import Other'\nimport «Sub».«Node»\nimport Gap\n"
        )
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Gap: Extra, Root, Sub.Node", result.stdout)

    def test_new_import_in_disconnected_source(self):
        (self.root / "src/Other.lean").write_text("import MathlibExtra.Missing\n")
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("MathlibExtra.Missing: Other", result.stdout)
        self.assertIn("MathlibExtra.Missing", result.stderr)

    def test_clean_checkout_rejects_restored_exclusions_but_scratch_allows_them(self):
        (self.root / "src/Known.lean").write_text("import Std\n")
        self.assertEqual(self.check().returncode, 0)
        result = self.check("--check-exclusions")
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("already present in src/: Known", result.stderr)
        (self.root / "tables/EXCLUDED.csv").write_text("module\nUnused\n")
        self.assertEqual(self.check("--check-exclusions").returncode, 0)

    def test_resolving_an_import_requires_removing_its_exception(self):
        (self.root / "src/Gap.lean").write_text("import Lean\n")
        result = self.check()
        self.assertEqual(result.returncode, 1)
        self.assertIn("stale: Gap", result.stderr)
        self.allowed.write_text("")
        self.assertEqual(self.check().returncode, 0)

    def test_replacing_a_name_in_the_allowlist_cannot_hide_a_new_gap(self):
        base = self.root / "base.txt"
        base.write_text("OldGap\n")
        result = self.check("--base-allowlist", base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("added to allowlist: Gap", result.stderr)
        base.write_text("Gap\nOldGap\n")
        self.assertEqual(self.check("--base-allowlist", base).returncode, 0)
