#!/usr/bin/env python3
"""Unit tests for tools/decl_shake.py covering elaboration-safety edge cases."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import decl_shake as ds


class DeclShakeTests(unittest.TestCase):
    def _run_shake(self, files: dict[str, str], roots: list[str], root_decls: list[str] | None = None):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            for mod, content in files.items():
                p = src / (mod.replace(".", "/") + ".lean")
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(content, encoding="utf-8")
            loader = ds.SourceLoader(None, src)
            parsed = ds.build_closure(loader, roots)
            return ds.shake(parsed, roots, root_decls)

    def test_drops_unreachable_decl_and_empty_module(self):
        files = {
            "Dead": "def unusedHelper : Nat := 42\ntheorem unusedThm : unusedHelper = 42 := rfl\n",
            "Live": "def keepMe : Nat := 7\ndef dropMe : Nat := 99\n",
            "Root": "import Dead\nimport Live\ntheorem rootThm : keepMe = 7 := rfl\n",
        }
        res = self._run_shake(files, ["Root"], ["rootThm"])
        st = res["stats"]
        self.assertEqual(st["dropped_modules"], 1)
        self.assertNotIn("Dead", res["emitted"])
        self.assertIn("keepMe", res["emitted"]["Live"])
        self.assertNotIn("dropMe", res["emitted"]["Live"])
        self.assertNotIn("import Dead", res["emitted"]["Root"])
        self.assertIn("import Live", res["emitted"]["Root"])

    def test_preserves_instances_simp_notation_and_decide_unfold(self):
        files = {
            "Elab": (
                "def innerVal : Nat := 5\n"
                "@[simp] theorem inner_simp : innerVal = 5 := rfl\n"
                "instance : Inhabited Nat := ⟨0⟩\n"
                "infixl:65 \" +++ \" => Nat.add\n"
                "def deadInElab : Nat := 123\n"
            ),
            "KernelDec": (
                "def hiddenStep (n : Nat) : Nat := n + 1\n"
                "def checkFlag : Bool := hiddenStep 2 == 3\n"
                "def deadKernel : Bool := false\n"
            ),
            "Root": (
                "import Elab\n"
                "import KernelDec\n"
                "theorem rootOk : checkFlag = true := by decide +kernel\n"
            ),
        }
        res = self._run_shake(files, ["Root"], ["rootOk"])
        elab_out = res["emitted"]["Elab"]
        self.assertIn("inner_simp", elab_out)
        self.assertIn("innerVal", elab_out)
        self.assertIn("instance", elab_out)
        self.assertIn("infixl:65", elab_out)
        self.assertNotIn("deadInElab", elab_out)

        k_out = res["emitted"]["KernelDec"]
        self.assertIn("checkFlag", k_out)
        self.assertIn("hiddenStep", k_out)
        self.assertNotIn("deadKernel", k_out)

    def test_refuses_writing_to_src(self):
        r = subprocess.run(
            [sys.executable, "-I", "-B", str(Path(__file__).with_name("decl_shake.py")),
             "--src-dir", "src", "--roots", "Images2752", "--out-dir", "src"],
            capture_output=True, text=True,
        )
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("must never point to src/", r.stderr)


if __name__ == "__main__":
    unittest.main()
