"""Focused unit tests for generators.CandidateProductCell6_16 and its twelve committed Lean modules."""
from pathlib import Path
import unittest

from generators import CandidateProductCell6_16 as cell616
from generators import CandidateProductRows as product_rows

ROOT = Path(__file__).resolve().parents[1]


class TestCandidateProductCell616(unittest.TestCase):
    def test_store_receipt_slices_and_twelve_committed_modules(self):
        survivors, edges = cell616.build_tables_6_16()
        for sh in (0, 1):
            sc_full, rk_full = product_rows.tables(sh)
            for key, row in sc_full.items():
                self.assertEqual(survivors[sh, *key], row)
            for key, row in rk_full.items():
                if key[1] + key[2] <= 6:
                    self.assertEqual(edges[sh, *key], row)

        store = cell616.compute_store_6_16(survivors, edges)
        cell616.verify_receipt_6_16(store)

        self.assertEqual(len(store["all_states"]), 462)
        self.assertEqual(sum(len(v) for v in store["supp_by_j"].values()), 3576)
        self.assertEqual(len(store["edge_groups"]), 129)

        slices_by_j = cell616.compute_step_slices(store)
        self.assertEqual(sum(len(v) for v in slices_by_j.values()), 122)
        for j in range(11):
            slices = slices_by_j[j]
            self.assertEqual(slices[0][0], 0)
            self.assertEqual(slices[-1][1], 462)
            for (a, b), (c, d) in zip(slices, slices[1:]):
                self.assertLess(a, b)
                self.assertEqual(b, c)
                self.assertLess(c, d)

        modules = cell616.emit_lean_modules_6_16(store)
        self.assertEqual(len(cell616.MODULE_RELPATHS), 12)
        self.assertEqual(tuple(modules.keys()), cell616.MODULE_RELPATHS)
        for rel in cell616.MODULE_RELPATHS:
            committed = (ROOT / rel).read_bytes()
            self.assertEqual(modules[rel], committed, f"mismatch in {rel}")

        manifest_bytes = cell616.format_sha256_manifest(modules)
        committed_manifest = (ROOT / "data" / "CandidateProductCell6_16.sha256").read_bytes()
        self.assertEqual(manifest_bytes, committed_manifest)

        defs_txt = modules["src/Uniform2752FinalPProductCell6_16Defs.lean"].decode("utf-8")
        g_a_txt = modules["src/Uniform2752FinalPProductCell6_16GBankA.lean"].decode("utf-8")
        g_b_txt = modules["src/Uniform2752FinalPProductCell6_16GBankB.lean"].decode("utf-8")
        data_txt = modules["src/Uniform2752FinalPProductCell6_16Data.lean"].decode("utf-8")

        self.assertNotIn("private def gSub_", defs_txt)
        self.assertNotIn("private def eSub_", defs_txt)
        self.assertNotIn("String", defs_txt)
        self.assertNotIn("Char", defs_txt)
        self.assertNotIn("if p ∈ fiberSet6_16", defs_txt)
        self.assertNotIn("filter_univ_mem", defs_txt)
        self.assertNotIn("and_iff_right", defs_txt)
        self.assertIn("def rawRankGroup6_16 : ℕ → ℕ → ℕ → ℕ → List ℕ", defs_txt)
        self.assertIn("def unpackCompactEdge (pack : ℕ) : CompactEdge :=", defs_txt)
        self.assertIn("set_option linter.constructorNameAsVariable false\n\n/-- Concrete root-fiber", defs_txt)
        self.assertIn("private theorem mem_filter_univ_aux", defs_txt)
        self.assertIn("theorem mem_fiberSet6_16", defs_txt)
        self.assertIn("attribute [local irreducible] fiberSet6_16", defs_txt)
        self.assertIn("def cellTable6_16OfReceipt", defs_txt)
        self.assertIn("def cellTable6_16FromReceipt", defs_txt)
        self.assertIn("#print axioms cellTable6_16FromReceipt", defs_txt)

        self.assertIn("theorem gSub_eq_0 :", g_a_txt)
        self.assertIn("theorem gSub_eq_15 :", g_a_txt)
        self.assertIn("#print axioms gSub_eq_15", g_a_txt)
        self.assertIn("theorem gSub_eq_16 :", g_b_txt)
        self.assertIn("theorem gSub_eq_31 :", g_b_txt)
        self.assertIn("#print axioms gSub_eq_31", g_b_txt)

        ebank_specs = (
            ("EBankA1", 0, 7),
            ("EBankA2", 8, 15),
            ("EBankA3", 16, 23),
            ("EBankA4", 24, 31),
            ("EBankB1", 32, 39),
            ("EBankB2", 40, 47),
            ("EBankB3", 48, 55),
            ("EBankB4", 56, 63),
        )
        for suffix, lo, hi in ebank_specs:
            rel = f"src/Uniform2752FinalPProductCell6_16{suffix}.lean"
            eb_txt = modules[rel].decode("utf-8")
            self.assertEqual(eb_txt.count(":= by decide +kernel"), 8)
            self.assertIn(f"theorem eSub_eq_{lo} :", eb_txt)
            self.assertIn(f"theorem eSub_eq_{hi} :", eb_txt)
            self.assertIn(f"#print axioms eSub_eq_{hi}", eb_txt)

        for expected in (
            "import Uniform2752FinalPProductCell6_16Defs",
            "import Uniform2752FinalPProductCell6_16GBankA",
            "import Uniform2752FinalPProductCell6_16GBankB",
            "import Uniform2752FinalPProductCell6_16EBankA1",
            "import Uniform2752FinalPProductCell6_16EBankA2",
            "import Uniform2752FinalPProductCell6_16EBankA3",
            "import Uniform2752FinalPProductCell6_16EBankA4",
            "import Uniform2752FinalPProductCell6_16EBankB1",
            "import Uniform2752FinalPProductCell6_16EBankB2",
            "import Uniform2752FinalPProductCell6_16EBankB3",
            "import Uniform2752FinalPProductCell6_16EBankB4",
            "theorem gBank6_16_eq : gBank6_16 = buildGuardFeeBank6 :=",
            "theorem eBank6_16_eq : eBank6_16 = buildRankGroupBank6_16 :=",
            "theorem receipt6_16 : Receipt 6 V6_16 O6_16 G6_16 where",
            "def cellTable6_16Of {C : Type} [Fintype C]",
            "def cellTable6_16 (Cst : Reentry.PPage) : Reentry.CellTableC 0 5 :=",
            "#print axioms cellTable6_16",
        ):
            self.assertIn(expected, data_txt)
        self.assertNotIn("rw [gSub_eq_", data_txt)
        self.assertNotIn("rw [eSub_eq_", data_txt)


if __name__ == "__main__":
    unittest.main()
