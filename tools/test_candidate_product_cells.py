"""Focused unit tests for generators.CandidateProductCells (batches a46 + a47 and CellTableCV2)."""
from pathlib import Path
import unittest

from generators import CandidateProductCells as pcells

ROOT = Path(__file__).resolve().parents[1]


class TestCandidateProductCells(unittest.TestCase):
    def test_batch_coverage_and_active_a46_a47_manifest(self):
        # Verify BATCH_SPECS a46..a52 partition all 39 remaining Product cells and loads 7..27.
        all_batch_cells = []
        all_batch_gbanks = []
        for bname in sorted(pcells.BATCH_SPECS.keys()):
            spec = pcells.BATCH_SPECS[bname]
            all_batch_cells.extend(spec["cells"])
            all_batch_gbanks.extend(spec["gbanks"])
        self.assertEqual(len(all_batch_cells), 39)
        self.assertEqual(tuple(sorted(all_batch_cells)), pcells.REMAINING_CELLS)
        self.assertEqual(tuple(sorted(all_batch_gbanks)), tuple(range(7, 28)))

        _, edge_groups = pcells.build_shared_shape_tables()
        self.assertEqual(len(edge_groups), 234)
        self.assertEqual(sum(len(g) for g in edge_groups.values()), 5138)

        a46_spec = pcells.BATCH_SPECS["a46"]
        a46_mods = pcells.emit_bundle(
            shared=a46_spec["shared"],
            shared_v2=a46_spec["shared_v2"],
            v2_upgrades=a46_spec["v2_upgrades"],
            gbanks=a46_spec["gbanks"],
            cells=a46_spec["cells"],
            v2_cells=a46_spec["v2_cells"],
        )
        self.assertEqual(len(a46_mods), 35)

        a47_spec = pcells.BATCH_SPECS["a47"]
        a47_mods = pcells.emit_bundle(
            shared=a47_spec["shared"],
            shared_v2=a47_spec["shared_v2"],
            v2_upgrades=a47_spec["v2_upgrades"],
            gbanks=a47_spec["gbanks"],
            cells=a47_spec["cells"],
            v2_cells=a47_spec["v2_cells"],
        )
        # 1 CommonV2 + 2 V2 upgrades (7_16, 8_16) + 9 GBankQ9..11 + 6 * 10 cell modules = 72 modules.
        self.assertEqual(len(a47_mods), 72)
        self.assertTrue(set(a46_mods.keys()).isdisjoint(set(a47_mods.keys())))

        # Also exercise full un-SIMD 49-lane & 72-slot pad cross-check on both u = 16 and u = 32.
        for q_chk, u_chk in ((9, 16), (9, 32)):
            pcells.verify_cell_receipt(pcells.cached_verified_cell_store(q_chk, u_chk), full_unpacked=True)

        # Every a47 module must be present on disk and match byte-for-byte; any a46 module on disk
        # (e.g. on main after landing both batches) must also match byte-for-byte.
        for rel, expected in a47_mods.items():
            path = ROOT / rel
            self.assertTrue(path.is_file(), f"missing committed a47 file {rel}")
            self.assertEqual(expected, path.read_bytes(), f"mismatch in {rel}")
        for rel, expected in a46_mods.items():
            path = ROOT / rel
            if path.is_file():
                self.assertEqual(expected, path.read_bytes(), f"mismatch in {rel}")

        active_mods = dict(a46_mods)
        active_mods.update(a47_mods)
        self.assertEqual(len(active_mods), 107)

        manifest = pcells.format_sha256_manifest(ROOT, active_mods)
        committed_manifest = (ROOT / "data" / "CandidateProductCells.sha256").read_bytes()
        self.assertEqual(manifest, committed_manifest)
        manifest_txt = manifest.decode("utf-8")
        self.assertIn("  generators/CandidateProductCells.py\n", manifest_txt)
        self.assertIn("  tools/test_candidate_product_cells.py\n", manifest_txt)
        self.assertEqual(len(manifest_txt.strip().splitlines()), 109)

        v2_common_txt = a47_mods["src/Uniform2752FinalPProductCellCommonV2.lean"].decode("utf-8")
        self.assertIn("theorem rat_ceil_div_eq_ceilDiv_all", v2_common_txt)
        self.assertIn("theorem roundOffers_exactOffersOf_eq", v2_common_txt)
        self.assertIn("theorem offersOK_of_receipt", v2_common_txt)
        self.assertIn("def cellTableV2Ge9FromReceipt", v2_common_txt)

        for q in (7, 8):
            up_txt = a47_mods[f"src/Uniform2752FinalPProductCell{q}_16V2.lean"].decode("utf-8")
            self.assertIn(f"def Oe{q}_16 : ExactOffers :=", up_txt)
            self.assertIn(f"theorem roundOffers_Oe{q}_16 : roundOffers Oe{q}_16 = O{q}_16 :=", up_txt)
            self.assertIn(f"theorem hOe{q}_16 : OffersOK {q} Oe{q}_16 :=", up_txt)
            self.assertIn(f"def cellTableV2_{q}_16 : Reentry.CellTableCV2 0 {q - 1} :=", up_txt)

        for q, u in a47_spec["cells"]:
            k_idx = 0 if u == 16 else 1
            d_txt = a47_mods[f"src/Uniform2752FinalPProductCell{q}_{u}Data.lean"].decode("utf-8")
            self.assertIn(f"theorem roundOffers_Oe{q}_{u} : roundOffers Oe{q}_{u} = O{q}_{u} :=", d_txt)
            self.assertIn(f"theorem hOe{q}_{u} : OffersOK {q} Oe{q}_{u} :=", d_txt)
            self.assertIn(
                f"theorem receipt{q}_{u} : Receipt {q} V{q}_{u} (roundOffers Oe{q}_{u}) G{q}_{u} :=",
                d_txt,
            )
            self.assertIn(f"Reentry.CellTableCV2 {k_idx} {q - 1}", d_txt)
            self.assertIn(
                f"(hscalar : ScalarRootBound {k_idx} (νCell {k_idx}) (ZCell {k_idx}) L{q}_{u})",
                d_txt,
            )


if __name__ == "__main__":
    unittest.main()
