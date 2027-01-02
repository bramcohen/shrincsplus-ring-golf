"""Fixtures for the bundle, resource and root checks."""
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

import bundle_audit as audit
import job_summary as job
import leaf_report as report


class BundleTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.args = SimpleNamespace(checklist=self.root / "list.toml", bundle="tip")

    def test_rss(self):
        (self.root / "A.log").write_text("Maximum resident set size (kbytes): 9437184")
        (self.root / "B.log").write_text(f"{11 * job.GIB + 1} maximum resident set size")
        (self.root / "C.log").write_text("failed")
        self.assertEqual(list(job.memory(self.root)), [
            ("A", "watch", 9 * job.GIB), ("B", "over", 11 * job.GIB + 1), ("C", "unknown", None)])

    def test_pins(self):
        self.args.checklist.write_text('[[leaf]]\nid="L"\nmodule="A"\nsha="abcd"')
        with patch.object(audit, "revision", side_effect=str), \
             patch.object(audit, "inventory", return_value={"A": "new"}), \
             patch.object(audit, "git", return_value=b"100644 blob old\tsrc/A.lean"):
            self.assertEqual(list(audit.pins(self.args)), [("L", "A", "abcd", "old", "new")])

    def test_merge_edits(self):
        self.args.base = "base"
        self.args.owners = ["owner"]
        trees = {"base": {"A": "old"}, "tip": {"A": "new", "B": "b"}, "owner": {"B": "b"}}
        with patch.object(audit, "lean_files", side_effect=trees.get):
            self.assertEqual(list(audit.provenance(self.args)), [("A", "new")])

    def test_dag(self):
        self.args.checklist.write_text("""
[[group]]
id="A"
children=["A.ASM", "B"]
[[group]]
id="empty"
children=[]
[[leaf]]
id="A.ASM"
premises=[]
[[leaf]]
id="B"
premises=["B","missing"]
""")
        self.assertEqual(set(audit.dag(self.args)), {
            ("A.ASM", "uncovered", "B"), ("empty", "empty"),
            ("B", "cycle"), ("B", "missing", "missing")})

    def test_lake(self):
        cfg = {"lean_lib": [{"name": "Lib", "srcDir": "src", "roots": ["Root"],
                             "globs": ["A.*", "B.+"]}]}
        self.assertEqual(list(audit.lake_issues(cfg, {"A", "A.X", "B", "B.Y"})),
                         [("missing root", "Root"), ("uncovered", "B")])

    def test_duplicates(self):
        self.args.roots = ["A"]
        files = {"A": b"def x := 1", "B": b"def x:=1 /- hi -/"}

        def graph(tree, roots, visit):
            for name, data in files.items():
                visit(name, data)
            return {"A": ["B"], "B": []}

        with patch.object(audit, "revision", side_effect=str), \
             patch.object(audit, "inventory", return_value=files), \
             patch.dict(audit.plan, graph=graph):
            row, = audit.duplicates(self.args)
            self.assertEqual(row[:2], ("normalized", sum(map(len, files.values()))))

    def test_closure(self):
        with patch.object(report.subprocess, "run") as scan, patch.object(report, "probe") as probe:
            scan.return_value.returncode = 1
            self.assertFalse(report.closure_ok(self.root, "tip", "A", "A.root", False))
            probe.assert_not_called()
            scan.return_value.returncode = 0
            probe.return_value = [("failed", "A.root [unapproved]")]
            self.assertFalse(report.closure_ok(self.root, "tip", "A", "A.root", False))

    def test_summary(self):
        self.args.directory = self.root / "job"
        self.args.directory.mkdir()
        self.args.artifacts = None
        self.args.summary = self.root / "summary.md"
        with patch.object(job.subprocess, "run") as run:
            run.return_value.returncode = 0
            run.return_value.stdout = "L\tcompiled\tA\tx\tx []\tabcd\t3.00\t4.00\n"
            self.assertEqual(job.summary(self.args, [("A", "watch", 9 * job.GIB)]), 0)
            text = self.args.summary.read_text()
            self.assertIn("3.00 | 4.00", text)
            self.assertIn("watch | 9.0000", text)
            self.assertEqual(list(self.args.directory.iterdir()), [])
            self.args.summary = self.args.directory / "summary.md"
            with self.assertRaises(ValueError):
                job.summary(self.args, [])

    def test_vendored_and_stale_globs_are_distinct(self):
        vendored = {"ShrincsGolf." + name for name in
                    ("Oracle", "Parameters", "Programs", "Riscv", "Security", "Statements")}
        cfg = {"lean_lib": [
            {"name": "ShrincsGolf", "srcDir": "src", "globs": ["ShrincsGolf.*"]},
            {"name": "Uniform2754", "srcDir": "src", "roots": ["Root"],
             "globs": ["Root", "Stale"]}]}
        modules = vendored | {"Root", "ShrincsGolf", "New"}
        self.assertEqual(list(audit.lake_issues(cfg, modules)),
                         [("missing glob", "Stale"), ("uncovered", "New")])
        cfg["lean_lib"][1]["globs"] = ["Root", "New"]
        self.assertEqual(list(audit.lake_issues(cfg, modules)), [])
