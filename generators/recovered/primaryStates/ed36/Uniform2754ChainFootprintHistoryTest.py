"""Regression checks for the CH15 production root selection."""
import unittest

import Uniform2754ChainFootprint as ledger


class ProductionTests(unittest.TestCase):
    def setUp(self):
        self.choices = {k: {ledger.REPAIR + name for name in pair}
                        for k, pair in ledger.HISTORIES.items()}
        self.lanes = {ledger.REPAIR + name for name in (
            "Lane", "LaneAdd", "LaneCharge", "LaneSum", "LaneBound", "ExactLane",
            "Fold", "FoldInt", "SixRound", "Trim", "ProbePilot", "GapSparseOctets",
            "PackedKernel", "PackedResult", "PackedChecked", "PackedGuard", "PackedBand",
            "Guarded", "CapTest", "LightTest", "Guarded7Proof", "PackedSweep",
            "PackedOnline", "PackedBuild", "PackedTranscript", "OnlineTest",
            "SweepTest", "BuildTest", "BuildTest16B0N512Proof", "PackedEmit",
            "PackedCertify", "FactoryTest115B48N8Proof", "EmitTest", "CertifyTest")}
        families = ("LightTest", "Guarded", "CapTest", "SweepTest", "BuildTest",
                    "OnlineTest", "EmitTest", "CertifyTest")
        self.pilots = {
            "Uniform2754SmallPinPeakPilot", ledger.REPAIR + "OctetPilot128",
            ledger.REPAIR + "OctetPilot1024", ledger.REPAIR + "FactoryTest115B48N8",
            ledger.REPAIR + "FactoryTest115B48N64",
            *(ledger.REPAIR + kind + tag for kind in families
              for tag in ("16", "0B48", "16B16", "115B48", "0U4", "115U2048",
                          "16B0N512", "115B48N1993")),
            *(ledger.REPAIR + f"Lane{width}N{n}"
              for width in [2, 4, 8] for n in [128, 1024]),
        }
        self.files = dict.fromkeys(self.lanes.union(self.pilots, *self.choices.values()))

    def test_select_one(self):
        for key, names in self.choices.items():
            choice, roots, skipped = ledger.production_roots(self.files, key)
            self.assertEqual(choice, key)
            self.assertEqual(roots, sorted(self.lanes | names))
            self.assertEqual(skipped, self.files.keys() - set(roots))

    def test_no_broad_lane_filter(self):
        for name in ("Lane1N1", "Lane2N1Sum", "Lane2", "Lane4Next", "Lane8N32Proof"):
            self.assertIsNone(ledger.BENCHMARK.fullmatch(ledger.REPAIR + name))
        self.assertIsNone(ledger.BENCHMARK.fullmatch("Uniform2754FinalGuarded21"))
        self.assertTrue(all(ledger.BENCHMARK.fullmatch(m) for m in self.pilots))

    def test_dependencies(self):
        choice, roots, skipped = ledger.production_roots(self.files)
        self.assertEqual(choice, "fold")
        g = ledger.Graph()
        for n in self.files:
            g.add(n, "")
        g.add(ledger.REPAIR + "Trim", f"import {ledger.REPAIR}GapTrimQuote\n")
        g.add(ledger.REPAIR + "GapTrimQuote", f"import {ledger.REPAIR}GapTrimPlan\n")
        view = g.closure(roots)
        info = ledger.history_info(view, choice, skipped)
        self.assertEqual(set(info["required_imports"]), self.choices["trim"])
        for n in self.pilots:
            with self.assertRaises(ValueError):
                ledger.history_info(set(view) | {n}, choice, skipped)

    def test_earlier_revision(self):
        files = dict.fromkeys(self.lanes)
        self.assertEqual(ledger.production_roots(files), (None, sorted(files), set()))
        files.update(dict.fromkeys(self.choices["round"]))
        self.assertEqual(ledger.production_roots(files)[0], "round")
        with self.assertRaises(ValueError):
            ledger.production_roots(files, "fold")


if __name__ == "__main__":
    unittest.main()
