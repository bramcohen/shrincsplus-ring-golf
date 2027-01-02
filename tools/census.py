#!/usr/bin/env python3
"""Print a Markdown census of the current checklist, optionally against a Git revision."""
import argparse
from pathlib import Path
import runpy
import subprocess
import tomllib

checklist = runpy.run_path(str(Path(__file__).with_name("checklist.py")))
ROOT = checklist["ROOT"]
PATH = checklist["TOML_PATH"]


def census(data):
    errors, stats = checklist["check_checklist"](data)
    if errors:
        raise ValueError("\n".join(errors))
    checked = stats["checked"]
    return {
        "Leaves": stats["leaves_total"],
        "Written": stats["leaves_total"] - stats["unwritten"],
        "Built": stats["built"] + checked,
        "Audited": stats["audited_not_built"] + checked,
        "Checked": checked,
        "At risk": stats["at_risk"],
        "Unowned": stats["unowned"],
    }


def previous(ref):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True)

    sha = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()
    data = tomllib.loads(git("show", f"{sha}:{PATH.relative_to(ROOT).as_posix()}"))
    return sha, census(data)


def table(now, before=None):
    if before is None:
        yield "| Measure | Current |"
        yield "|---|---:|"
    else:
        yield "| Measure | Previous | Current | Change |"
        yield "|---|---:|---:|---:|"
    for label, count in now.items():
        if before is None:
            yield f"| {label} | {count} |"
        else:
            old = before[label]
            yield f"| {label} | {old} | {count} | {count-old:+d} |"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--since", metavar="REV", help="compare with the checklist at REV")
    args = parser.parse_args()
    try:
        now = census(checklist["load_data"]())
        sha, before = previous(args.since) if args.since else (None, None)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    print("Measured from the working checklist. Counts overlap.")
    if sha:
        print(f"Changes are relative to `{sha}`.")
    print()
    print(*table(now, before), sep="\n")


if __name__ == "__main__":
    main()
