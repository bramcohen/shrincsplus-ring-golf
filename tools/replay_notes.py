"""Replay the published reduction checks from the checkout root (Python 3.11+, POSIX)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import hashlib
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import tomllib


NOTES = Path("docs/reduction")
SCRIPTS = NOTES / "scripts"
SLOW_SECONDS = 600
TAIL_BYTES = 2048
PROBES = {
    "GMP": ("gmpxx.h", ["-lgmpxx", "-lgmp"]),
    "Boost": ("boost/multiprecision/cpp_int.hpp", []),
}


def load_checks(selected, jobs=1):
    with (NOTES / "replay.toml").open("rb") as f:
        checks = tomllib.load(f)
    scripts = {p.stem for p in SCRIPTS.glob("*.py")}
    names = set(selected) if selected else scripts | set(checks)
    unknown = names - (scripts & set(checks))
    if unknown:
        raise ValueError("missing script or manifest entry: " + ", ".join(sorted(unknown)))
    if not names:
        raise ValueError("no scripts found")

    entries = [(name, spec) for name, spec in checks.items()
               if name in names and spec != {"uncited": True}]
    if jobs == 1:
        for entry in entries:
            check_entry(entry, scripts, checks)
    else:
        # Only read notes. Surface the first error in manifest order.
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for _ in pool.map(lambda entry: check_entry(entry, scripts, checks), entries):
                pass
    return {name: spec for name, spec in checks.items() if name in names}


def check_entry(entry, scripts, checks):
    name, spec = entry
    note = spec["note"]
    if not isinstance(note, str) or not note.endswith(".md"):
        raise ValueError(f"{name}: expected a Markdown note")
    # The manifest includes ../CHECKLIST.md alongside the reduction notes.
    path = (NOTES / note).resolve()
    if not path.is_relative_to(NOTES.parent.resolve()):
        raise ValueError(f"{name}: citation outside docs")
    if not re.search(rf"\b{re.escape(name)}\.py\b", path.read_text()):
        raise ValueError(f"{name}: missing citation in {note}")
    if "helper" in spec or "missing" in spec:
        reason = spec.get("helper", spec.get("missing"))
        if len(spec) != 2 or not isinstance(reason, str) or not reason.strip():
            raise ValueError(f"{name}: expected one skip reason")
        if "helper" in spec:
            consumer = checks.get(reason, {})
            if reason not in scripts or not ("lines" in consumer or "line_count" in consumer):
                raise ValueError(f"{name}: invalid consumer {reason}")
        return
    extra = spec.keys() - {
        "note", "args", "needs", "commits", "git_input", "lines", "line_count", "stream",
        "exporter", "report_inputs", "sha256",
    }
    if extra:
        raise ValueError(f"{name}: unknown fields {sorted(extra)}")
    for field in ("args", "needs", "commits", "lines"):
        values = spec.get(field, [])
        if not isinstance(values, list) or not all(isinstance(v, str) and v for v in values):
            raise ValueError(f"{name}: invalid {field}")
    for commit in spec.get("commits", []):
        if not re.fullmatch("[0-9a-f]{40}", commit):
            raise ValueError(f"{name}: invalid commit {commit!r}")
    if "git_input" in spec and not re.fullmatch(r"[0-9a-f]{40}:[\w./-]+", spec["git_input"]):
        raise ValueError(f"{name}: invalid git_input")
    if "{input}" in spec.get("args", []) and "git_input" not in spec:
        raise ValueError(f"{name}: missing git_input")
    if "exporter" in spec:
        if spec["exporter"] not in scripts or {"args", "git_input"} & spec.keys():
            raise ValueError(f"{name}: expected a script exporting the sole input directory")
    if "report_inputs" in spec:
        batches = spec["report_inputs"]
        if (not isinstance(batches, list) or not batches
                or {"args", "git_input", "exporter"} & spec.keys()
                or any(not isinstance(batch, list)
                       or not all(isinstance(v, str) and v for v in batch) for batch in batches)):
            raise ValueError(f"{name}: expected report_inputs with one argument list per batch")
    if "sha256" in spec and not re.fullmatch("[0-9a-f]{64}", spec["sha256"]):
        raise ValueError(f"{name}: invalid sha256")
    lines = spec.get("lines", [])
    if spec.get("stream", "stdout") not in ("stdout", "stderr"):
        raise ValueError(f"{name}: invalid stream")
    if "line_count" in spec:
        count = spec["line_count"]
        if type(count) is not int or count <= 0 or "lines" in spec:
            raise ValueError(f"{name}: expected a positive line_count instead of lines")
    elif not 1 <= len(lines) <= 2 or any(not s.strip() or "\n" in s or "\r" in s for s in lines):
        raise ValueError(f"{name}: expected one or two output lines")
    if set(spec.get("needs", [])) - {"c++", "git", "pkg-config", *PROBES}:
        raise ValueError(f"{name}: unknown prerequisite")



@cache
def missing_tool(tool):
    if tool not in PROBES:
        if not shutil.which(tool):
            return tool
        if tool == "pkg-config":
            # Both scripts using pkg-config request the C++ binding, not just GMP.
            probe = subprocess.run(["pkg-config", "--exists", "gmpxx"], timeout=30)
            if probe.returncode:
                return "pkg-config for gmpxx"
        return None
    if not shutil.which("c++"):
        return "c++"
    header, libraries = PROBES[tool]
    with tempfile.TemporaryDirectory() as tmp:
        probe = subprocess.run(
            ["c++", "-std=c++17", "-x", "c++", "-", *libraries, "-o", Path(tmp) / "probe"],
            input=f"#include <{header}>\nint main() {{}}\n", text=True, timeout=30,
        )
    return tool if probe.returncode else None


def skip_reason(spec):
    if "uncited" in spec:
        return "no citing note"
    if "helper" in spec:
        return f"helper for {spec['helper']}.py"
    if "missing" in spec:
        return "needs " + spec["missing"]
    for tool in spec.get("needs", []):
        missing = missing_tool(tool)
        if missing:
            return "needs " + missing
    commits = list(spec.get("commits", []))
    if "git_input" in spec:
        commits.append(spec["git_input"].split(":")[0])
    for commit in commits:
        if missing_tool("git"):
            return "needs git"
        check = subprocess.run(
            ["git", "rev-parse", "--verify", "--quiet", commit + "^{commit}"],
            stdout=subprocess.DEVNULL, timeout=30,
        )
        if check.returncode == 1:
            return "needs git commit " + commit[:8]
        check.check_returncode()
    return None


def measure(command, timeout, stdout, stderr, stdin=subprocess.DEVNULL):
    # wait4 gives this child’s high-water mark, not the maximum of prior replays.
    start = time.monotonic()
    deadline = start + timeout
    with subprocess.Popen(command, stdout=stdout, stderr=stderr, stdin=stdin,
                          start_new_session=True) as child:
        timed_out = False
        try:
            while True:
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                if pid:
                    break
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    timed_out = True
                    os.killpg(child.pid, signal.SIGKILL)
                    _, status, usage = os.wait4(child.pid, 0)
                    break
                time.sleep(min(0.05, remaining))
        except BaseException:
            os.killpg(child.pid, signal.SIGKILL)
            raise
        # We reaped the child ourselves. Popen must not wait a second time.
        child.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss // 1024 if sys.platform == "darwin" else usage.ru_maxrss
    return child.returncode, time.monotonic() - start, peak, timed_out


def matches(name, spec, out, err):
    label = spec.get("stream", "stdout")
    stream = out if label == "stdout" else err
    stream.seek(0)
    if "sha256" in spec:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != spec["sha256"]:
            print(f"{name}: expected {label} sha256 {spec['sha256']}, got {actual}", file=sys.stderr)
            return False
        stream.seek(0)
    if "line_count" in spec:
        count = sum(1 for _ in stream)
        if count == spec["line_count"]:
            return True
        print(f"{name}: expected {spec['line_count']} lines, got {count}", file=sys.stderr)
        return False
    missing = {line.encode() for line in spec["lines"]}
    for line in stream:
        missing.discard(line.removesuffix(b"\n").removesuffix(b"\r"))
        if not missing:
            return True
    print(f"{name}: absent {label} lines: {sorted(missing)!r}", file=sys.stderr)
    return False


def replay(name, spec, timeout):
    reason = skip_reason(spec)
    if reason:
        return f"skipped ({reason})", "-", None, "-"
    with (tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as out,
          tempfile.TemporaryFile() as err, open(Path(tmp) / "input", "w+b") as source):
        stdin = subprocess.DEVNULL
        if "git_input" in spec:
            subprocess.run(["git", "cat-file", "blob", spec["git_input"]],
                           stdout=source, check=True, timeout=30)
            source.seek(0)
            if "{input}" not in spec.get("args", []):
                stdin = source
        paths = {"{out}": tmp, "{input}": source.name}
        args = [paths.get(arg, arg) for arg in spec.get("args", [])]
        python = [sys.executable, "-I", "-B"]
        if "exporter" in spec:
            # This input is public but generated, not part of the checkout.
            directory = Path(tmp) / "export"
            producer = SCRIPTS / (spec["exporter"] + ".py")
            status, elapsed, rss, expired = measure(
                [*python, producer, "--export", directory], timeout, subprocess.DEVNULL, err,
            )
            if status or expired:
                err.seek(max(0, err.tell() - TAIL_BYTES))
                print(f"{name}: {producer.name} export failed: {err.read()!r}", file=sys.stderr)
                return "timeout" if expired else "failed", status, elapsed, rss
            err.seek(0)
            err.truncate()
            args = [directory]
        command = [*python, SCRIPTS / f"{name}.py"]
        wall = peak = 0
        # Some notes concatenate several runs of the script into its own --report.
        # All batches and the final report share one timeout and one high-water mark.
        for batch in spec.get("report_inputs", []):
            code, elapsed, rss, timed_out = measure([*command, *batch], timeout - wall, source, err)
            wall += elapsed
            peak = max(peak, rss)
            if code or timed_out:
                print(f"{name}: input batch {batch} failed", file=sys.stderr)
                break
        else:
            if "report_inputs" in spec:
                source.seek(0)
                stdin = source
                args = ["--report"]
            code, elapsed, rss, timed_out = measure([*command, *args], timeout - wall, out, err, stdin)
            wall += elapsed
            peak = max(peak, rss)
        if timed_out or code:
            result = "timeout" if timed_out else "failed"
        else:
            result = "pass" if matches(name, spec, out, err) else "mismatch"
        if result != "pass":
            for label, stream in (("stdout", out), ("stderr", err)):
                size = stream.seek(0, os.SEEK_END)
                if size:
                    stream.seek(max(0, size - TAIL_BYTES))
                    print(f"{name}: {label} tail: {stream.read()!r}", file=sys.stderr)
        return result, code, wall, peak


def report(line):
    print(line, flush=True)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as f:
            print(line, file=f)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scripts", nargs="*", help="script stems (default: require the entire inventory)")
    parser.add_argument("--timeout", type=int, default=7200, help="seconds per script (default: %(default)s)")
    parser.add_argument("--check", action="store_true", help="check manifest and citations without running scripts")
    parser.add_argument("--shard", nargs=2, type=int, metavar=("INDEX", "COUNT"),
                        help="run one zero-based slice of the full inventory")
    parser.add_argument("--jobs", type=int, default=1, help="parallel readers for --check only")
    opts = parser.parse_args()
    if opts.jobs < 1 or (opts.jobs != 1 and not opts.check):
        parser.error("--jobs must be positive and parallelism requires --check")
    if opts.shard:
        index, count = opts.shard
        if opts.scripts or not 0 <= index < count:
            parser.error("--shard requires the full inventory and 0 <= INDEX < COUNT")
    if opts.timeout <= 0:
        parser.error("--timeout must be positive")
    try:
        checks = load_checks(opts.scripts, opts.jobs)
    except (KeyError, OSError, TypeError, ValueError) as exc:
        parser.error(str(exc))
    if opts.check:
        print(f"Checked {len(checks)} manifest entries")
        return 0

    if opts.shard:
        checks = dict(list(checks.items())[index::count])
        report(f"### Replay {index + 1} of {count}\n")
    report("| Script | Note | Result | Exit | Wall s | Peak RSS KiB |")
    report("|---|---|---|---:|---:|---:|")
    slow = []
    mismatches = []
    failed = False
    for name, spec in checks.items():
        try:
            result, code, wall, peak = replay(name, spec, opts.timeout)
        except (OSError, subprocess.SubprocessError) as exc:
            print(f"{name}: {exc}", file=sys.stderr)
            result, code, wall, peak = "failed", "-", None, "-"
        seconds = "-" if wall is None else f"{wall:.2f}"
        report(f"| {name}.py | {spec.get('note', '-')} | {result} | {code} | {seconds} | {peak} |")
        if wall is not None and wall > SLOW_SECONDS:
            slow.append(f"{name}.py")
        if result == "mismatch":
            mismatches.append(f"{name}.py")
        if result in ("mismatch", "timeout", "failed"):
            failed = True
    report("\nOver 10 minutes: " + (", ".join(slow) or "none"))
    report("\nOutput mismatches: " + (", ".join(mismatches) or "none"))
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
