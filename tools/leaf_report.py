#!/usr/bin/env python3
"""Report declaration and axiom evidence from a single trusted Lean build."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
FAST = re.compile(r"debug\.byAsSorry(?!\s*(?:=|:=)\s*false)|fast[-_]deps", re.I)

# Use the same collector as #print axioms. Restrict suffix resolution to
# declarations introduced by this module, including structure projections.
PROBE = """import Lean
import MODULE_NAME
open Lean
run_cmd
  let env ← getEnv
  let some i := env.header.moduleNames.idxOf? `MODULE_NAME
    | throwError "module missing"
  let names := env.header.moduleData[i]!.constNames
  for suffix in (REQUESTS : List String) do
    let hits := names.filter fun n =>
      n.toString == suffix || n.toString.endsWith ("." ++ suffix)
    let mut axs : Array Name := #[]
    if hits.size == 1 then
      axs ← collectAxioms hits[0]!
    IO.println ("RESULT " ++ (toJson (hits.map toString, axs.map toString)).compress)
"""


def classify(names, axioms, fast):
    if not names:
        return "import-only", "missing declaration"
    if len(names) != 1:
        return "failed", "ambiguous " + ", ".join(names)
    detail = names[0] + " [" + ", ".join(axioms) + "]"
    if "sorryAx" in axioms:
        return "sorry", detail
    if fast:
        return "failed", "fast-deps evidence"
    if set(axioms) - ALLOWED:
        return "failed", detail
    return "compiled", detail


def probe(root, module, leaves, fast):
    if not MODULE.fullmatch(module):
        raise ValueError("invalid module name")
    if not root.joinpath(*module.split(".")).with_suffix(".olean").is_file():
        return [("import-only", "no module artifact")] * len(leaves)
    requests = json.dumps([x["theorem"] for x in leaves], ensure_ascii=False)
    source = PROBE.replace("MODULE_NAME", module).replace("REQUESTS", requests)
    paths = [str(root)]
    if os.getenv("LEAN_PATH"):
        paths.append(os.environ["LEAN_PATH"])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "LeafProbe.lean"
        path.write_text(source, encoding="utf-8")
        run = subprocess.run(["lean", str(path)], text=True, capture_output=True,
                             env=dict(os.environ, LEAN_PATH=os.pathsep.join(paths)))
    if run.returncode:
        print(module, run.stdout, run.stderr, file=sys.stderr)
        raise ValueError("Lean import or probe failed")
    rows = [json.loads(line[7:]) for line in run.stdout.splitlines()
            if line.startswith("RESULT ")]
    if len(rows) != len(leaves):
        raise ValueError("incomplete probe output")
    return [classify(names, axs, fast) for names, axs in rows]


def log_evidence(root):
    fast = False
    blocked = {}
    for path in root.rglob("*"):
        if path.suffix in {".log", ".txt", ".jsonl", ".json", ".out", ".err"}:
            with path.open(errors="replace") as stream:
                for line in stream:
                    fast |= bool(FAST.search(line))
                    probe = re.match(r"probe, imports only, not compiled:\s+(\S+)", line)
                    failure = re.match(r"(\S+) rc (-?\d+)\b", line)
                    if probe:
                        blocked.setdefault(probe[1], ("import-only", "probe log"))
                    if failure and int(failure[2]):
                        blocked[failure[1]] = ("failed", "nonzero return code")
                    if (re.search(r"Exit status:\s*[1-9]|Command terminated by signal|OOM: killed", line)
                            and path.suffix == ".log"):
                        blocked[path.stem] = ("failed", "module log")
    return fast, blocked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checklist", type=Path)
    parser.add_argument("build", type=Path, help="root of the module tree and build logs")
    args = parser.parse_args()
    if not args.build.is_dir():
        parser.error("missing build directory")
    with args.checklist.open("rb") as stream:
        leaves = tomllib.load(stream)["leaf"]
    fast, blocked = log_evidence(args.build)
    groups = defaultdict(list)
    for leaf in leaves:
        groups[leaf["module"]].append(leaf)
    results = {}
    for module, group in groups.items():
        try:
            if module in blocked:
                rows = [blocked[module]] * len(group)
            else:
                rows = probe(args.build.resolve(), module, group, fast)
        except (ValueError, OSError) as exc:
            rows = [("failed", str(exc))] * len(group)
        for leaf, row in zip(group, rows, strict=True):
            results[leaf["id"]] = row
    for leaf in leaves:
        status, reason = results[leaf["id"]]
        print(leaf["id"], status, leaf["module"], leaf["theorem"], reason, sep="\t")
    return int(any(status != "compiled" for status, _ in results.values()))


if __name__ == "__main__":
    sys.exit(main())
