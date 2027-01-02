"""Census tests with small, validated leaf inventories."""
import unittest
from unittest.mock import patch

import census


def inventory():
    base = dict(module="A", theorem="t", statement="ok", premises=[], owner="a",
                est_days=0.5, sha="abcd", job="", auditor="", verdict="")
    audited = dict(base, auditor="b", verdict="SOUND")
    leaves = [dict(base, id="W"), dict(base, id="B", job="job"),
              dict(audited, id="A"), dict(audited, id="C", job="job"),
              dict(base, id="U", owner="unassigned", sha="", risk="open")]
    return dict(group=[dict(id="CERT", title="Root", children=[x["id"] for x in leaves])],
                leaf=leaves)


class CensusTest(unittest.TestCase):
    def test_overlap(self):
        self.assertEqual(census.census(inventory()), {
            "Leaves": 5, "Written": 4, "Built": 2, "Audited": 2,
            "Checked": 1, "At risk": 1, "Unowned": 1})

    def test_invalid_snapshot(self):
        data = inventory()
        data["leaf"][3]["auditor"] = "a"
        with self.assertRaisesRegex(ValueError, "auditor cannot equal owner"):
            census.census(data)

    def test_changes(self):
        before = census.census(inventory())
        data = inventory()
        data["leaf"][-1].update(sha="ef01", owner="b", risk="")
        now = census.census(data)
        rows = list(census.table(now, before))
        self.assertIn("| Written | 4 | 5 | +1 |", rows)
        self.assertIn("| Unowned | 1 | 0 | -1 |", rows)
        self.assertIn("| Built | 2 | 2 | +0 |", rows)
        self.assertIn("| Written | 5 |", list(census.table(now)))

    def test_revision_is_read_without_checkout(self):
        with patch.object(census.subprocess, "check_output", side_effect=["a"*40+"\n", ""]) as git, \
             patch.object(census.tomllib, "loads", return_value=inventory()):
            sha, counts = census.previous("HEAD~1")
            self.assertEqual(counts["Audited"], 2)
            self.assertEqual(git.call_args.args[0], ["git", "show", sha + ":docs/lean/checklist.toml"])
