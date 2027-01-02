#!/usr/bin/env python3
"""Propose job fields from a trusted leaf report and the corresponding job log."""
import argparse
import difflib
import hashlib
import json
import subprocess
from pathlib import Path
import re
import runpy
import sys
import tomllib

report = runpy.run_path(str(Path(__file__).with_name("leaf_report.py")))
JOB = re.compile(r"[A-Za-z0-9_./:+-]+")


def summary_rows(text):
    """Read the job_summary.py leaf table, never the later RSS table."""
    header = "| Leaf | Status | Module | Name | Evidence | Checklist SHA | CPU s | Wall s |"
    lines = text.splitlines()
    if lines.count(header) != 1 or report["FAST"].search(text):
        raise ValueError("expected one clean job summary leaf table")
    start = lines.index(header) + 1
    if lines[start:start+1] != ["|---|---|---|---|---|---|---:|---:|"]:
        raise ValueError("invalid summary divider")
    rows = []
    for line in lines[start+1:]:
        if not line.strip():
            break
        fields = line.split("|")
        if len(fields) != 10 or fields[0] or fields[-1] or "\t" in line:
            raise ValueError("malformed summary row")
        rows.append("\t".join(f.strip().replace("&#124;", "|") for f in fields[1:-1]))
    return "\n".join(rows)


def propose(text, rows, job, log):
    if not JOB.fullmatch(job) or not log.strip() or report["FAST"].search(job + "\n" + log):
        raise ValueError("invalid job, missing log evidence or fast-deps build")
    evidence = {}
    for line in rows.splitlines():
        fields = line.split("\t")
        if len(fields) not in (6, 8) or fields[0] in evidence:
            raise ValueError("malformed or duplicate report row")
        key, status, module, theorem, reason, sha = fields[:6]
        if status == "compiled":
            match = re.fullmatch(r"([^ ]+) \[([^\]]*)\]", reason)
            if not match or not ("." + match[1]).endswith("." + theorem):
                raise ValueError(f"bad declaration evidence for {key}")
            if match[2] and set(match[2].split(", ")) - report["ALLOWED"]:
                raise ValueError(f"bad axiom evidence for {key}")
        evidence[key] = status, module, theorem, sha
    leaves = tomllib.loads(text)["leaf"]
    if set(evidence) != {leaf["id"] for leaf in leaves}:
        raise ValueError("report and checklist leaf sets differ")
    blocks = re.split(r"(?m)(?=^\[\[leaf\]\]\s*$)", text)
    if len(blocks) != len(leaves) + 1:
        raise ValueError("unexpected checklist layout")
    for i, leaf in enumerate(leaves, 1):
        status, module, theorem, sha = evidence[leaf["id"]]
        if (module, theorem, sha) != (leaf["module"], leaf["theorem"], leaf["sha"]):
            raise ValueError(f"stale report for {leaf['id']}")
        if status == "compiled" and sha and not leaf["job"]:
            blocks[i], count = re.subn(r'(?m)^(job[ \t]*=[ \t]*)""', rf'\g<1>"{job}"', blocks[i])
            if count != 1:
                raise ValueError(f"unexpected job layout for {leaf['id']}")
            leaf["job"] = job
    result = "".join(blocks)
    if tomllib.loads(result)["leaf"] != leaves:
        raise ValueError("proposed changes do not match requested jobs")
    return result


def verify_receipt(receipt, job, raw_report, raw_log, rows, root):
    """Check a trusted builder's detached receipt before applying any edit."""
    meta = json.loads(report["physical_file"](receipt).read_bytes())
    revision = meta["revision"]
    if (not re.fullmatch("[0-9a-f]{40}", revision)
            or meta["job"] != job or meta["toolchain"] != report["PIN"].read_text().strip()
            or meta["debug.byAsSorry"] is not False or meta["debug.skipKernelTC"] is not False
            or meta["log_sha256"] != hashlib.sha256(raw_log).hexdigest()
            or meta["report_sha256"] != hashlib.sha256(raw_report).hexdigest()):
        raise ValueError("job receipt does not match inputs or required compiler options")
    report["check_tree"](root)
    for line in rows.splitlines():
        _, status, module, _, _, sha, *_ = line.split("\t")
        if status != "compiled" or not sha:
            continue
        if not report["MODULE"].fullmatch(module) or not re.fullmatch("[0-9a-f]{4,40}", sha):
            raise ValueError("invalid recorded module or revision")
        rel = Path(*module.split("."))
        artifact = root / rel.with_suffix(".olean")
        with artifact.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != meta["oleans"][module]:
            raise ValueError(f"artifact mismatch for {module}")
        source = "src/" + rel.with_suffix(".lean").as_posix()
        def blob(ref):
            return subprocess.check_output(["git", "rev-parse", "--verify", ref + ":" + source],
                                           cwd=report["PIN"].parent)
        if blob(sha) != blob(revision):
            raise ValueError(f"source changed since {sha} for {module}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checklist", type=Path)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("report", type=Path, nargs="?")
    inputs.add_argument("--summary", type=Path, help="Markdown from job_summary.py")
    parser.add_argument("--job", required=True)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--receipt", type=Path, help="trusted builder receipt for writes")
    parser.add_argument("--artifacts", type=Path, help="physical module tree for writes")
    args = parser.parse_args()
    try:
        old = report["physical_file"](args.checklist).read_bytes().decode()
        raw = report["physical_file"](args.summary or args.report).read_bytes()
        log = report["physical_file"](args.log).read_bytes()
        rows = summary_rows(raw.decode()) if args.summary else raw.decode()
        new = propose(old, rows, args.job, log.decode(errors="replace"))
        if args.write and old != new:
            if not args.receipt or not args.artifacts:
                parser.error("writing changed jobs requires --receipt and --artifacts")
            verify_receipt(args.receipt, args.job, raw, log, rows, args.artifacts)
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    name = str(args.checklist)
    sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                               fromfile=name, tofile=name))
    if args.write and old != new:
        args.checklist.write_bytes(new.encode())


if __name__ == "__main__":
    main()
