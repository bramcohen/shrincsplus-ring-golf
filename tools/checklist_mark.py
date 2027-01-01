#!/usr/bin/env python3
"""Propose job fields from a trusted leaf report and the corresponding job log."""
import argparse
import difflib
from pathlib import Path
import re
import runpy
import sys
import tomllib

report = runpy.run_path(str(Path(__file__).with_name("leaf_report.py")))
JOB = re.compile(r"[A-Za-z0-9_./:+-]+")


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checklist", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--job", required=True)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    old = args.checklist.read_bytes().decode()
    try:
        new = propose(old, args.report.read_text(), args.job, args.log.read_text(errors="replace"))
    except ValueError as exc:
        parser.error(str(exc))
    name = str(args.checklist)
    sys.stdout.writelines(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                               fromfile=name, tofile=name))
    if args.write and old != new:
        args.checklist.write_bytes(new.encode())


if __name__ == "__main__":
    main()
