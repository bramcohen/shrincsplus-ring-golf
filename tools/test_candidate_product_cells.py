"""Focused unit tests for generators.CandidateProductCells across ACTIVE_BATCHES and rad m >= 5."""
from pathlib import Path
import unittest
from unittest.mock import patch

from generators import CandidateProductCells as pcells

ROOT = Path(__file__).resolve().parents[1]


def parse_emitted_raw_rad(defs_txt, q, u):
    """Parse nested match table `def rawRad{q}_{u} (j k m : ℕ) : ℕ :=` from Defs.lean."""
    block = defs_txt.split(f"def rawRad{q}_{u} (j k m : ℕ) : ℕ :=", 1)[1].split("\n\n", 1)[0]
    out = {}
    cur_j = cur_k = None
    for raw in block.splitlines():
        s = raw.strip()
        if raw.startswith("  | ") and not s.endswith("=> 0"):
            cur_j = int(s.removeprefix("| ").removesuffix(" =>"))
        elif raw.startswith("      | ") and not s.endswith("=> 0"):
            cur_k = int(s.removeprefix("| ").removesuffix(" =>"))
        elif raw.startswith("          | ") and " => " in s:
            m_str, v_str = s.removeprefix("| ").split(" => ")
            if m_str != "_":
                out[cur_j, cur_k, int(m_str)] = int(v_str, 0)
    return out


def parse_packed_rad(defs_txt):
    """Decode independently using the character ranges of the Lean decoder."""
    def number(word):
        if not word:
            raise ValueError("empty radius field")
        n = 0
        for c in map(ord, word):
            if c in (44, 45, 92) or not 35 <= c <= 126:
                raise ValueError("invalid radius digit")
            n = 89 * n + c - (35 if c < 44 else 37 if c < 92 else 38)
        return n

    fields = defs_txt.split('eval% buildRawRadBank "', 1)[1].split('"', 1)[0].split(',')
    idx = 0
    table = {}
    for delta, value in zip(fields[::2], fields[1::2], strict=True):
        idx += number(delta)
        jk, m = divmod(idx, 32)
        j, k = divmod(jk, 9)
        if j > 10 or (j, k, m) in table:
            raise ValueError("invalid radius coordinate")
        table[j, k, m] = number(value)
    return table


class TestCandidateProductCells(unittest.TestCase):
    def test_batch_coverage_and_active_manifest(self):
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

        survivors, edge_groups = pcells.build_shared_shape_tables()
        self.assertEqual(len(edge_groups), 234)
        self.assertEqual(sum(len(g) for g in edge_groups.values()), 5138)

        active_batches = pcells.ACTIVE_BATCHES
        latest_batch = active_batches[-1]
        latest_cells = pcells.BATCH_SPECS[latest_batch]["cells"]
        built = []
        compute_store = pcells.compute_cell_store

        def checked_store(q, u, *args, **kwargs):
            # Run extra checks while the bundle still owns this cell, not on a second store.
            store = compute_store(q, u, *args, **kwargs)
            built.append((q, u))
            if (q, u) in latest_cells[:2]:
                # Independent 49-lane and 72-slot pad checks, in addition to packed verification.
                with self.subTest(unpacked=(q, u)):
                    pcells.verify_cell_receipt(store, full_unpacked=True)
            if (q, u) in (latest_cells[0], latest_cells[-1]):
                self.check_emitted_rad(q, u, store)
            return store

        # A warm byte cache would skip store construction and the checks above.
        pcells.emit_cell_modules_cached.cache_clear()
        active_mods = {}
        latest_mods = {}

        with patch.object(pcells, "compute_cell_store", checked_store):
            for bname in active_batches:
                spec = pcells.BATCH_SPECS[bname]
                is_latest = bname == latest_batch
                b_mods = pcells.emit_bundle(
                    shared=spec["shared"],
                    shared_v2=spec["shared_v2"],
                    v2_upgrades=spec["v2_upgrades"],
                    gbanks=spec["gbanks"],
                    cells=spec["cells"],
                    v2_cells=spec["v2_cells"],
                    verify=is_latest,
                )
                self.assertTrue(set(active_mods.keys()).isdisjoint(set(b_mods.keys())))
                active_mods.update(b_mods)
                if is_latest:
                    latest_mods = b_mods

        self.assertCountEqual(built, latest_cells)
        # Keep the fast emitter independent of the full stores.
        for q_chk, u_chk in latest_cells[:2]:
            fast_mods = pcells.emit_cell_modules_v2(
                pcells.compute_cell_emit_spec(q_chk, u_chk, survivors, edge_groups)
            )
            for rel, content in fast_mods.items():
                self.assertEqual(content, latest_mods[rel], f"fast/full emit mismatch in {rel}")
            stem = f"src/Uniform2752FinalPProductCell{q_chk}_{u_chk}"
            self.assertNotIn(stem + "StepG.lean", fast_mods)
            self.assertNotIn(stem + "StepF1.lean", fast_mods)
            self.assertIn(f"src/Uniform2752FinalPProductGBankQ{q_chk}Guard.lean", latest_mods)
            if u_chk == 32:
                defs = fast_mods[stem + "Defs.lean"].decode()
                self.assertIn(f"if 4 ≤ j then Cell{q_chk}_16.rad{q_chk}_16 j k m", defs)
                self.assertIn(f"buildRadBankLowFromValT fullLow valTBank{q_chk}_32 {q_chk} 32", defs)
                for step in ("C", "D1", "D", "E1", "E", "F"):
                    self.assertNotIn(stem + f"Step{step}.lean", fast_mods)
                    self.assertIn(f"src/Uniform2752FinalPProductCell{q_chk}_16Step{step}.lean", latest_mods)

        # Every latest-batch cell module must be committed on disk; any prior-batch module present
        # on disk (e.g. on main after landing active batches) must also match byte-for-byte.
        for q, u in latest_cells:
            defs_rel = f"src/Uniform2752FinalPProductCell{q}_{u}Defs.lean"
            data_rel = f"src/Uniform2752FinalPProductCell{q}_{u}Data.lean"
            self.assertTrue((ROOT / defs_rel).is_file(), f"missing committed {defs_rel}")
            self.assertTrue((ROOT / data_rel).is_file(), f"missing committed {data_rel}")
        for rel, expected in active_mods.items():
            path = ROOT / rel
            if path.is_file():
                self.assertEqual(expected, path.read_bytes(), f"mismatch in {rel}")

        manifest = pcells.format_sha256_manifest(ROOT, active_mods)
        committed_manifest = (ROOT / "data" / "CandidateProductCells.sha256").read_bytes()
        self.assertEqual(manifest, committed_manifest)
        manifest_txt = manifest.decode("utf-8")
        self.assertIn("  generators/CandidateProductCells.py\n", manifest_txt)
        self.assertIn("  tools/test_candidate_product_cells.py\n", manifest_txt)
        self.assertEqual(len(manifest_txt.strip().splitlines()), len(active_mods) + 2)

        for q, u in latest_cells:
            k_idx = 0 if u == 16 else 1
            d_txt = latest_mods[f"src/Uniform2752FinalPProductCell{q}_{u}Data.lean"].decode("utf-8")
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

    def test_emitted_rad_covers_all_discarded_queries_and_fails_if_m_ge_5_missing(self):
        survivors, edge_groups = pcells.build_shared_shape_tables()
        # The first and last latest-batch cells are checked during bundle emission.
        for q, u in ((7, 16), (8, 16)):
            self.check_emitted_rad(q, u, pcells.compute_cell_store(q, u, survivors, edge_groups))

    def check_emitted_rad(self, q, u, store):
        with self.subTest(rad=(q, u)):
            self.assertEqual((store["q"], store["u"]), (q, u))
            emitted = pcells.emitted_rad_table(store)
            queried = pcells.discarded_rad_queries(store)
            nz_m_ge_5 = [(k3, v) for k3, v in queried.items() if k3[2] >= 5 and v > 0]
            self.assertGreater(len(nz_m_ge_5), 0, f"expected m >= 5 discarded queries at ({q}, {u})")
            if (q, u) == (7, 16):
                self.assertEqual(
                    sum(1 for (_, _, m), v in emitted.items() if m >= 5 and v > 0), 57
                )
                self.assertEqual(store["O_pay"][10, (1, 0, 0, 0, 0)], 28081408057009057532223)
            elif (q, u) == (8, 16):
                self.assertEqual(
                    sum(1 for (_, _, m), v in emitted.items() if m >= 5 and v > 0), 96
                )

            # 1. Every discarded-term query (j, k, m) must match emitted_rad_table(store).
            for k3, exp_val in queried.items():
                self.assertEqual(
                    emitted.get(k3, 0),
                    exp_val,
                    f"missing discarded rad entry {k3} at ({q}, {u})",
                )

            # 2. Check the literal emission before C1 synthesis as well as the final bank.
            cell_mods = (
                pcells.emit_cell_modules_v2(store) if q >= 9 else pcells.emit_cell_modules(store)
            )
            defs_txt = cell_mods[f"src/Uniform2752FinalPProductCell{q}_{u}Defs.lean"].decode("utf-8")
            if pcells.uses_shared_guard(q, u):
                tag = f"{q}_{u}"
                self.assertIn(f"def valTBank{tag} : NatBank := eval% buildValTBank fullLow {q} {u}", defs_txt)
                low = "Low" if u == 32 else ""
                suffix = "_low" if u == 32 else ""
                self.assertIn(
                    f"def radBank{tag}{suffix} : NatBank := eval% buildRadBank{low}FromValT fullLow valTBank{tag} {q} {u}",
                    defs_txt,
                )
                self.assertIn(f"radBank{tag}{suffix}.get ((j * 9 + k) * 32 + m)", defs_txt)
                # The checked evaluator replaces these literal cases in the delivered modules.
                # Still parse every original coordinate and run the discarded-query checks.
                raw = pcells._emit_cell_modules_v2_raw(store)
                defs_txt = raw[f"src/Uniform2752FinalPProductCell{tag}Defs.lean"].decode()
            self.assertIn(f"def radBank{q}_{u} : NatBank :=", defs_txt)
            sample_k3, sample_val = nz_m_ge_5[0]
            if "eval% buildRawRadBank" in defs_txt:
                self.assertEqual(parse_packed_rad(defs_txt), emitted)
                defs_txt = "\n".join(pcells._literal_rad_cases(f"{q}_{u}", emitted))
            self.assertIn(f"| {sample_k3[2]} => 0x{sample_val:x}", defs_txt)
            self.assertEqual(parse_emitted_raw_rad(defs_txt, q, u), emitted)

            # 3. Negative checks: dropping m >= 5 (or even a single m >= 5 entry) MUST fail.
            trunc_m4 = {k3: v for k3, v in emitted.items() if k3[2] <= 4}
            with self.assertRaises(ValueError):
                pcells.verify_cell_receipt(store, full_unpacked=False, rad_override=trunc_m4)
            drop_one = dict(emitted)
            del drop_one[sample_k3]
            with self.assertRaises(ValueError):
                pcells.verify_cell_receipt(store, full_unpacked=False, rad_override=drop_one)


if __name__ == "__main__":
    unittest.main()
