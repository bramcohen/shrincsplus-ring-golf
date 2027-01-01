"""Exercise the public replay command in a miniature checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


TOOL = Path(__file__).with_name("replay_notes.py").resolve()


class ReplayTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.notes = self.root / "docs/reduction"
        self.scripts = self.notes / "scripts"
        self.scripts.mkdir(parents=True)
        self.manifest = self.notes / "replay.toml"
        self.summary = self.root / "summary"

    def add(self, name, code, fields='lines = ["total 12"]'):
        (self.scripts / f"{name}.py").write_text(code)
        with (self.notes / "Note.md").open("a") as note:
            print(f"See scripts/{name}.py: total 12", file=note)
        with self.manifest.open("a") as out:
            print(f'[{name}]\nnote = "Note.md"\n{fields}', file=out)

    def replay(self, *args, path=None):
        env = dict(os.environ, GITHUB_STEP_SUMMARY=str(self.summary))
        if path is not None:
            env["PATH"] = path
        return subprocess.run([sys.executable, "-I", "-B", TOOL, *args], cwd=self.root,
                              env=env, capture_output=True, text=True, timeout=15)

    def test_check_rejects_external_note(self):
        self.add("alpha", "")
        note = self.notes / "Note.md"
        outside = self.root / "outside.md"
        note.rename(outside)
        note.symlink_to(outside)
        result = self.replay("--check", "--jobs", "2")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("citation outside docs", result.stderr)

    def test_parallel_check(self):
        for name in ("alpha", "beta"):
            self.add(name, "raise SystemExit(1)")
        self.assertEqual(self.replay("--check", "--jobs", "2").returncode, 0)
        self.assertNotEqual(self.replay("--jobs", "2").returncode, 0)
        (self.notes / "Note.md").write_text("")
        result = self.replay("--check", "--jobs", "2")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("alpha: missing citation", result.stderr)

    def test_isolated_replay_and_summary(self):
        self.add("sample", """
import sys
from pathlib import Path
assert sys.flags.isolated and sys.dont_write_bytecode and __debug__
assert Path("docs/reduction/Note.md").is_file()
Path(sys.argv[1], "data").write_text("test")
print("total 12")
print("second check")
""", 'args = ["{out}"]\nlines = ["total 12", "second check"]')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        summary = self.summary.read_text()
        self.assertIn("sample.py", summary)
        self.assertIn("Note.md", summary)
        self.assertRegex(summary, r"pass \| 0 \| [0-9.]+ \| [1-9][0-9]*")

    def test_requires_full_stdout_lines_and_success(self):
        self.add("different", 'import sys; print("total 120"); print("total 12", file=sys.stderr)')
        self.add("failed", 'print("total 12"); raise SystemExit(7)')
        self.add("later", 'print("total 12")')
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"different.py.*mismatch")
        self.assertIn("total 12", run.stderr)
        self.assertRegex(run.stdout, r"failed.py.*failed \| 7")
        self.assertRegex(run.stdout, r"later.py.*pass")

    def test_checks_published_digest_even_when_the_line_matches(self):
        fields = ('lines = ["abc"]\n'
                  'sha256 = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"')
        self.add("exact", 'print("abc", end="")', fields)
        self.add("extra", 'print("abc")', fields)
        self.add("wrong_line", 'print("abc", end="")', fields.replace('"abc"', '"xyz"'))
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"exact.py.*pass")
        self.assertRegex(run.stdout, r"extra.py.*mismatch")
        self.assertRegex(run.stdout, r"wrong_line.py.*mismatch")
        self.assertIn("extra: expected stdout sha256", run.stderr)

    def test_rejects_invalid_digest_before_replay(self):
        self.add("bad", "", 'lines = ["abc"]\nsha256 = "not a digest"')
        run = self.replay("--check")
        self.assertEqual(run.returncode, 2)
        self.assertIn("invalid sha256", run.stderr)

    def test_checks_published_line_count_for_headerless_tables(self):
        self.add("table", 'print("row"); print("other")', 'line_count = 2')
        self.add("short", 'print("row")', 'line_count = 2')
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"table.py.*pass")
        self.assertRegex(run.stdout, r"short.py.*mismatch")
        self.assertIn("expected 2 lines, got 1", run.stderr)

    def test_explicit_stderr_for_generators_with_raw_stdout(self):
        self.add("generator", 'import sys; print("total 12", file=sys.stderr)',
                 'stream = "stderr"\nlines = ["total 12"]')
        self.add("wrong", 'print("total 12")', 'stream = "stderr"\nlines = ["total 12"]')
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"generator.py.*pass")
        self.assertRegex(run.stdout, r"wrong.py.*mismatch")

    def test_timeout_does_not_abort_remaining_checks(self):
        self.add("slow", "import time; time.sleep(60)")
        self.add("later", 'print("total 12")')
        run = self.replay("--timeout", "1")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"slow.py.*timeout")
        self.assertRegex(run.stdout, r"later.py.*pass")

    def test_uncited_entry_has_no_invented_note_or_pass(self):
        (self.scripts / "uncited.py").write_text("raise SystemExit(1)")
        self.manifest.write_text("[uncited]\nuncited = true\n")
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("uncited.py | - | skipped (no citing note)", run.stdout)

    @unittest.skipUnless(shutil.which("git"), "needs git")
    def test_pinned_input_as_stdin_and_argument(self):
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

        git("init", "-q")
        source = self.root / "input"
        source.write_text("total 12")
        git("add", "input")
        git("-c", "user.name=Test", "-c", "user.email=test@example.org",
            "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
        spec = f'git_input = "{git("rev-parse", "HEAD")}:input"\nlines = ["total 12"]'
        source.write_text("wrong revision")
        self.add("stream", "import sys; print(sys.stdin.read())", spec)
        self.add("file", "import sys; print(open(sys.argv[1]).read())",
                 spec + '\nargs = ["{input}"]')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.count("| pass |"), 2)

    def test_exported_inputs_are_fresh_and_only_consumer_output_counts(self):
        self.add("producer", """
import sys
from pathlib import Path
if len(sys.argv) > 1:
    assert sys.argv[1] == "--export"
    path = Path(sys.argv[2])
    path.mkdir()
    (path / "data").write_text("total 12")
print("total 12")
""")
        fields = 'exporter = "producer"\nlines = ["total 12"]'
        self.add("reader", """
import sys
from pathlib import Path
print((Path(sys.argv[1]) / "data").read_text())
""", fields)
        self.add("silent", "", fields)
        run = self.replay("reader", "silent")
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"reader.py.*pass")
        self.assertRegex(run.stdout, r"silent.py.*mismatch")

    def test_report_uses_all_batches_and_propagates_generation_failure(self):
        code = """
import sys
if sys.argv[1:] == ["--report"]:
    print("total", sum(map(int, sys.stdin)))
elif sys.argv[1:] == ["bad"]:
    raise SystemExit(9)
else:
    print(sum(map(int, sys.argv[1:])))
"""
        for name, batches in [("good", '[["5"], ["3", "4"]]'), ("bad", '[["12"], ["bad"]]')]:
            self.add(name, code, f'report_inputs = {batches}\nlines = ["total 12"]')
        run = self.replay()
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertRegex(run.stdout, r"good.py.*pass")
        self.assertRegex(run.stdout, r"bad.py.*failed \| 9")

    def test_rejects_empty_or_ambiguous_report_batches(self):
        for value in ('[]', '["7"]', '[[1]]', '[[]]\nargs = ["7"]'):
            with self.subTest(value=value):
                self.manifest.write_text("")
                self.add("bad", "", f'report_inputs = {value}\nlines = ["total 12"]')
                self.assertIn("report_inputs", self.replay("--check").stderr)

    def test_missing_pkg_config_is_a_skip(self):
        self.add("native", "raise SystemExit(2)", 'needs = ["pkg-config"]\nlines = ["total 12"]')
        run = self.replay(path="")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (needs pkg-config)", run.stdout)

    def test_missing_gmpxx_package_metadata_is_a_skip(self):
        probe = self.root / "pkg-config"
        probe.write_text("#!/bin/sh\nexit 1\n")
        probe.chmod(0o755)
        self.add("native", "raise SystemExit(2)", 'needs = ["pkg-config"]\nlines = ["total 12"]')
        run = self.replay(path=str(self.root))
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (needs pkg-config for gmpxx)", run.stdout)

    def test_missing_compiler_is_a_skip(self):
        self.add("native", "raise SystemExit(2)", 'needs = ["c++"]\nlines = ["total 12"]')
        run = self.replay(path="")
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (needs c++)", run.stdout)

    @unittest.skipUnless(shutil.which("git"), "needs git")
    def test_missing_history_skips_only_dependent_scripts(self):
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        self.add("historical", "raise SystemExit(1)",
                 'commits = ["1111111111111111111111111111111111111111"]\nlines = ["total 12"]')
        self.add("local", 'print("total 12")')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (needs git commit 11111111)", run.stdout)
        self.assertRegex(run.stdout, r"local.py.*pass")

    def test_rejects_ambiguous_git_revisions(self):
        self.add("bad", "", 'commits = ["HEAD"]\nlines = ["total 12"]')
        run = self.replay("--check")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("invalid commit", run.stderr)

    def test_helpers_and_unavailable_inputs_never_count_as_passes(self):
        self.add("consumer", 'print("total 12")')
        self.add("module", "raise SystemExit(1)", 'helper = "consumer"')
        self.add("inputs", "raise SystemExit(1)", 'missing = "private CSVs"')
        run = self.replay()
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertIn("skipped (helper for consumer.py)", run.stdout)
        self.assertIn("skipped (needs private CSVs)", run.stdout)
        self.assertEqual(run.stdout.count("| pass |"), 1)

    def test_citation_must_name_the_exact_script(self):
        self.add("short", 'print("total 12")')
        (self.notes / "Note.md").write_text("See scripts/not_short.py")
        run = self.replay("--check")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("missing citation", run.stderr)

    def test_rejects_helper_with_no_runnable_consumer(self):
        self.add("first", "", 'helper = "second"')
        self.add("second", "", 'helper = "first"')
        run = self.replay("--check")
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("invalid consumer", run.stderr)

    def test_shards_cover_every_entry_once_and_require_the_full_inventory(self):
        for name in ("one", "two", "three"):
            self.add(name, 'print("total 12")')
        runs = [self.replay("--shard", str(index), "2") for index in range(2)]
        for run in runs:
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("| pass |", run.stdout)
        combined = "".join(run.stdout for run in runs)
        for name in ("one", "two", "three"):
            self.assertEqual(combined.count(f"| {name}.py |"), 1)
        self.assertEqual(self.replay("--shard", "2", "2").returncode, 2)
        (self.scripts / "forgotten.py").touch()
        self.assertIn("forgotten", self.replay("--shard", "0", "2").stderr)

    def test_rejects_skipped_helper_consumer(self):
        self.add("helper", "", 'helper = "missing"')
        self.add("missing", "", 'missing = "private inputs"')
        run = self.replay("--check")
        self.assertEqual(run.returncode, 2)
        self.assertIn("invalid consumer", run.stderr)

    def test_missing_manifest_entry_is_not_a_pass(self):
        self.add("covered", 'print("total 12")')
        (self.scripts / "forgotten.py").touch()
        run = self.replay()
        self.assertNotEqual(run.returncode, 0)
        self.assertIn("forgotten", run.stderr)
