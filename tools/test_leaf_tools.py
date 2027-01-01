"""End-to-end fixture checks for the queue tools."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import probe_plan

TOOLS = Path(__file__).resolve().parent


def cli(tool, *args):
    return subprocess.run([sys.executable, "-I", "-B", str(TOOLS / (tool + ".py")), *args],
                          capture_output=True, text=True)


class LeafTools(unittest.TestCase):
    def test_report_and_mark(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            checklist, log, tsv = root / "list.toml", root / "build.out", root / "out.tsv"
            old = '[[leaf]]\nid="x"\nmodule="Example"\ntheorem="ok"\nsha="abcd"\njob=""\n'
            checklist.write_text(old)
            log.write_text("probe, imports only, not compiled: Example\n")
            result = cli("leaf_report", checklist, root)
            self.assertEqual(result.returncode, 1)
            self.assertIn("x\timport-only", result.stdout)
            args = (checklist, tsv, "--job", "test", "--log", log)
            tsv.write_text(result.stdout)
            self.assertEqual(cli("checklist_mark", *args, "--write").stdout, "")
            log.write_text("Example rc 0\n")
            tsv.write_text("x\tcompiled\tExample\tok\tA.ok [propext]\tabcd\n")
            self.assertIn('+job="test"', cli("checklist_mark", *args).stdout)
            self.assertEqual(checklist.read_text(), old)
            log.write_text("-Ddebug.byAsSorry=true")
            self.assertNotEqual(cli("checklist_mark", *args, "--write").returncode, 0)
            self.assertEqual(checklist.read_text(), old)
            log.write_text("Example rc 0\n")
            unbound = cli("checklist_mark", *args, "--write")
            self.assertNotEqual(unbound.returncode, 0)
            self.assertIn("--receipt", unbound.stderr)
            self.assertEqual(checklist.read_text(), old)

    def test_plan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            deps = {}
            for name, text in {"A": "import Bridge", "Bridge": "import B",
                               "B": "", "C": "import B"}.items():
                path = root / (name + ".lean")
                path.write_text(text)
                deps[name] = probe_plan.header_imports(path.read_text())
            self.assertEqual(list(probe_plan.jobs(deps, {"A", "B", "C"})), [["A", "C"]])
            independent = {str(i): [] for i in range(41)}
            jobs = list(probe_plan.jobs(independent, set(independent)))
            self.assertEqual(list(map(len, jobs)), [40, 1])
            self.assertEqual(set().union(*jobs), set(independent))

    def test_mark_from_summary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            checklist, log, md = root / "list.toml", root / "build.out", root / "summary.md"
            old = '[[leaf]]\nid="x"\nmodule="Example"\ntheorem="ok"\nsha="abcd"\njob=""\n'
            checklist.write_text(old)
            log.write_text("Example rc 0\n")
            text = """# Build report
| Leaf | Status | Module | Name | Evidence | Checklist SHA | CPU s | Wall s |
|---|---|---|---|---|---|---:|---:|
| x | compiled | Example | ok | A.ok [propext] | abcd | 3 | 4 |

## Measured peak RSS by module
| Example | within | 1 |
"""
            md.write_text(text)
            args = (checklist, "--summary", md, "--job", "test", "--log", log)
            dry = cli("checklist_mark", *args)
            self.assertEqual(dry.returncode, 0, dry.stderr)
            self.assertIn('+job="test"', dry.stdout)
            self.assertEqual(checklist.read_text(), old)
            for invalid in (text + text, text.replace("abcd", "ef01"),
                            text.replace("propext", "sorryAx"), text.replace(" | 4 |", "")):
                md.write_text(invalid)
                self.assertNotEqual(cli("checklist_mark", *args, "--write").returncode, 0)
            md.write_text(text)
            log.write_text("-Ddebug.byAsSorry=true")
            self.assertNotEqual(cli("checklist_mark", *args, "--write").returncode, 0)
            self.assertEqual(checklist.read_text(), old)

    def test_receipt_required_for_writes(self):
        import hashlib
        import json

        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=TOOLS, text=True).strip()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            checklist, log, tsv = root / "list.toml", root / "build.out", root / "out.tsv"
            receipt, artifact = root / "receipt.json", root / "Images2752.olean"
            old = (f'[[leaf]]\nid="x"\nmodule="Images2752"\ntheorem="ok"\n'
                   f'sha="{rev}"\njob=""\n')
            checklist.write_text(old)
            log.write_text("Images2752 rc 0\n")
            tsv.write_text(f"x\tcompiled\tImages2752\tok\tA.ok [propext]\t{rev}\n")
            artifact.write_bytes(b"fixture")
            def digest(path):
                return hashlib.sha256(path.read_bytes()).hexdigest()
            data = {"job": "test", "revision": rev,
                    "toolchain": (TOOLS.parent / "lean-toolchain").read_text().strip(),
                    "debug.byAsSorry": False, "debug.skipKernelTC": False,
                    "log_sha256": digest(log), "report_sha256": digest(tsv),
                    "oleans": {"Images2752": digest(artifact)}}
            args = (checklist, tsv, "--job", "test", "--log", log, "--receipt", receipt,
                    "--artifacts", root, "--write")
            for field, value in (("job", "other"), ("debug.skipKernelTC", True),
                                 ("report_sha256", "wrong"), ("oleans", {"Images2752": "stale"})):
                receipt.write_text(json.dumps({**data, field: value}))
                self.assertNotEqual(cli("checklist_mark", *args).returncode, 0)
                self.assertEqual(checklist.read_text(), old)
            receipt.write_text(json.dumps(data))
            success = cli("checklist_mark", *args)
            self.assertEqual(success.returncode, 0, success.stderr)
            self.assertEqual(checklist.read_text(), old.replace('job=""', 'job="test"'))
