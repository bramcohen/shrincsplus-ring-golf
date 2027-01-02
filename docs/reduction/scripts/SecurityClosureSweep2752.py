"""Replay the local import sweep. Optional queue records only affect the probe plan."""
import argparse
import hashlib
import json
from graphlib import TopologicalSorter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from build import header_imports

REV = "87924eee01dd9416a1625140ab46e374455db805"
ROOTS = ["SecurityClose2752", "Uniform2752CertificateReduced", "SignLogCompleteAssembly2752"]


def graph(revision):
    tree = subprocess.check_output(
        ["git", "ls-tree", "-r", revision, "src"], cwd=ROOT, text=True)
    blobs = {path[4:-5].replace("/", "."): sha
             for line in tree.splitlines() for _, _, sha, path in [line.split(None, 3)]
             if path.endswith(".lean")}
    edges, hashes = {}, {}
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        counts = []
        for root in ROOTS:
            pending = [root]
            while pending:
                name = pending.pop()
                if name in edges:
                    continue
                proc.stdin.write((blobs[name] + "\n").encode())
                proc.stdin.flush()
                oid, kind, size = proc.stdout.readline().split()
                data = proc.stdout.read(int(size))
                if oid.decode() != blobs[name] or kind != b"blob" or proc.stdout.read(1) != b"\n":
                    raise ValueError(name)
                hashes[name] = hashlib.sha256(data).hexdigest()
                edges[name] = [x for x in header_imports(data.decode()) if x in blobs]
                pending.extend(edges[name])
            counts.append(len(edges))
        print("cumulative local modules", *counts)
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("git cat-file failed")
    return edges, hashes, blobs


def plan(queue, edges, hashes, blobs, order):
    # Only reuse a result when all local imports match in the very same job.
    # The VM supplies the pinned ShrincsGolf libraries outside MANIFEST.tsv.
    # Count only project modules when comparing with these records.
    project = {m for m in edges if not m.startswith("ShrincsGolf")}
    seen = set()
    for path in sorted((queue / "builds").glob("*/MANIFEST.tsv")):
        done = queue / "done" / (path.parent.name + ".json")
        if not done.is_file():
            continue
        success = json.loads(done.read_text()).get("result") == "PASS"
        matches = set()
        unresolved = []
        for row in path.read_text().splitlines()[1:]:
            module, origin, digest, _, state, _ = row.split("\t")
            if module not in project or origin != "src" or hashes[module] != digest:
                continue
            if state == "cached" or success:
                matches.add(module)
            elif state == "build":
                unresolved.append(module)
        for module in unresolved:
            log = path.with_name(module + ".log")
            if log.is_file() and log.read_bytes().rstrip().endswith(b"Exit status: 0"):
                matches.add(module)
        for m in order:
            if m in matches and not all(x in matches for x in edges[m] if x in project):
                matches.remove(m)
        seen.update(matches)
    failed = {m for line in (queue / "failed_modules.txt").read_text().splitlines()
              for m, oid in [line.split("|")] if m in edges and blobs[m] == oid}
    # Avoid re-running the already isolated hour-long table timeouts and
    # the two DP memory failures while their owners are repairing them.
    skip = set(failed)
    if "Uniform2752InteriorBandSieveBinsData5Rows" in edges:
        skip.update(m for m in edges if m.startswith("Uniform2752InteriorBandSieveBinsData"))
    skip.update(["Uniform2752SidesFastDP1", "Uniform2752SidesFastDP2"])
    ready = set()
    for m in order:
        if m not in skip and all(x in ready for x in edges[m]):
            ready.add(m)
    unknown = (ready & project) - seen
    targets = unknown - {x for m in unknown for x in edges[m]}
    fan = {x: 0 for x in edges}
    for deps in edges.values():
        for dep in set(deps):
            fan[dep] += 1
    print("matching", len(seen), "ready", len(ready), "unverified ready", len(unknown))
    for m in sorted(failed):
        print("record", m, fan[m], "matched" if m in seen else "unverified")
    targets = sorted(targets, key=lambda m: (-fan[m], m))
    for i in range(0, len(targets), 6):
        print("probe", *targets[i:i+6])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queue", type=Path)
    parser.add_argument("--revision", default=REV, help="full green-base commit hash")
    args = parser.parse_args()
    if len(args.revision) != 40 or any(c not in "0123456789abcdef" for c in args.revision):
        parser.error("supply a full lowercase commit hash")
    edges, hashes, blobs = graph(args.revision)
    order = list(TopologicalSorter(edges).static_order())
    print("local imports", sum(map(len, edges.values())))
    if args.queue:
        plan(args.queue, edges, hashes, blobs, order)
