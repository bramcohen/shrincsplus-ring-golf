"""Focused unit tests for generators.CandidateProductCells (a46 batch and q >= 9 ScalarRootBound)."""
from pathlib import Path
import unittest

from generators import CandidateProductCells as pcells

ROOT = Path(__file__).resolve().parents[1]


class TestCandidateProductCells(unittest.TestCase):
    def test_a46_shared_ebank_gbanks_cells_7_16_8_16_and_q9_preview(self):
        survivors, edge_groups = pcells.build_shared_shape_tables()
        self.assertEqual(len(edge_groups), 234)
        tot_edges = sum(len(g) for g in edge_groups.values())
        self.assertEqual(tot_edges, 5138)

        modules = pcells.emit_bundle(
            shared=True,
            gbanks=(7, 8),
            cells=((7, 16), (8, 16)),
        )
        # 1 Common + 18 SharedEBank + 6 GBankQ7..8 + 5 Cell7_16 + 5 Cell8_16 = 35 Lean modules.
        self.assertEqual(len(modules), 35)
        for rel, expected in modules.items():
            committed = (ROOT / rel).read_bytes()
            self.assertEqual(expected, committed, f"mismatch in {rel}")

        manifest = pcells.format_sha256_manifest(ROOT, modules)
        committed_manifest = (ROOT / "data" / "CandidateProductCells.sha256").read_bytes()
        self.assertEqual(manifest, committed_manifest)
        manifest_txt = manifest.decode("utf-8")
        self.assertIn("  generators/CandidateProductCells.py\n", manifest_txt)
        self.assertIn("  tools/test_candidate_product_cells.py\n", manifest_txt)
        self.assertEqual(len(manifest_txt.strip().splitlines()), 37)

        common_txt = modules["src/Uniform2752FinalPProductCellCommon.lean"].decode("utf-8")
        self.assertNotIn("String", common_txt)
        self.assertNotIn("Char", common_txt)
        self.assertIn("def ScalarRootBound", common_txt)
        self.assertIn("theorem checkStepFast_to_checkStep", common_txt)
        self.assertIn("theorem receiptOfCellChecks", common_txt)

        for q in (7, 8):
            data_txt = modules[f"src/Uniform2752FinalPProductCell{q}_16Data.lean"].decode("utf-8")
            self.assertIn(f"theorem receipt{q}_16 : Receipt {q} V{q}_16 O{q}_16 G{q}_16 :=", data_txt)
            self.assertIn(f"def cellTable{q}_16 (Cst : Reentry.PPage) : Reentry.CellTableC 0 {q - 1} :=", data_txt)
            self.assertNotIn("hscalar : ScalarRootBound", data_txt)

        # Also verify q >= 9 emission on both u = 16 and u = 32 ((9, 16) and (9, 32)) in memory!
        for q, u, k_idx in ((9, 16, 0), (9, 32, 1)):
            store_q9 = pcells.compute_cell_store(q, u, survivors, edge_groups)
            pcells.verify_cell_receipt(store_q9)
            mods_q9 = pcells.emit_cell_modules(store_q9)
            self.assertEqual(len(mods_q9), 5)
            d9_txt = mods_q9[f"src/Uniform2752FinalPProductCell{q}_{u}Data.lean"].decode("utf-8")
            self.assertIn(
                f"(hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{q}_{u})",
                d9_txt,
            )
            self.assertIn(f"Reentry.CellTableC {k_idx} {q - 1}", d9_txt)


if __name__ == "__main__":
    unittest.main()
