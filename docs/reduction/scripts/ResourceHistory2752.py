"""Source-matched historical module costs. No build or import traversal."""
from collections import defaultdict
from decimal import Decimal
from hashlib import sha1, sha256
from pathlib import Path
import re
import runpy
import sys

sample = runpy.run_path(str(Path(__file__).with_name("ResourceSamples2752.py")))
CUTOFF = "20261230T220000"


def inventory(manifest):
    modules = {}
    for group, rev, pattern in sample["GROUPS"]:
        for name, entry in sample["tree"](rev).items():
            if re.match(pattern, name):
                if group == "3.1":
                    group_id = "3.1.1" if name.startswith("SignMenu") else "3.1.2"
                else:
                    group_id = group
                assert name not in modules
                modules[name] = (group_id, *entry)
    assert sha256(manifest.read_bytes()).hexdigest() == (
        "430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13")
    scope = {row.split("\t")[0] for row in manifest.read_text().splitlines()[1:]}
    for name, entry in sample["tree"](sample["MAIN"]).items():
        if name not in scope:
            continue
        if name in modules or re.search("Reader|Coupled|FinalPProduct", name):
            continue
        for group, pattern in [("8.2", "Keygen"), ("8.3", "Verif"), ("8.1", "Image"),
                               ("7.3", "Sign"), ("9.2", "Quiet|FinalPGuard"),
                               ("9.3", "RimArithmetic"), ("9.5", "Paired|Ordinary")]:
            if re.search(pattern, name):
                modules[name] = (group, *entry)
                break
    return modules


def main(root, manifest):
    modules = inventory(manifest)
    costs, peaks = {}, {}
    jobs = []
    cpu = {}
    frozen = None
    if "--jobs" in sys.argv:
        names = Path(sys.argv[sys.argv.index("--jobs")+1]).read_text().splitlines()
        frozen = set(names)
        digest = sha256("\n".join(sorted(frozen)).encode()).hexdigest()
        if digest != "eeeea8989b533462547ee712ccd70675527c71d748da293a051d3ad98d7090ff":
            raise ValueError("expected the 702-job ledger inventory")
    for folder in sorted(root.iterdir()):
        if frozen is not None and folder.name not in frozen:
            continue
        key = folder.name.removeprefix("P-")
        if not re.match(r"\d{8}T\d{6}-", key) or key[:15] >= CUTOFF:
            continue
        if not (root.parent / "done" / (folder.name + ".json")).is_file():
            continue
        jobs.append(folder.name)
        for log in folder.glob("*.log"):
            name = log.stem
            if name not in modules:
                continue
            _, blob, size = modules[name]
            source = log.with_suffix(".lean")
            if not source.is_file() or source.stat().st_size != size:
                continue
            # Compare the Git object ID of the exact source bytes with ls-tree.
            header = f"blob {size}\0".encode()
            if sha1(header + source.read_bytes()).hexdigest() != blob:
                continue
            data = log.read_text(errors="replace")
            for rss in re.findall(r"(\d+)\s+maximum resident set size", data):
                peaks[name] = max(peaks.get(name, 0), int(rss))
            times = re.findall(r"([0-9.]+) real\s+", data)
            if len(times) == 1 and log.with_suffix(".olean").is_file() and "error:" not in data:
                real = Decimal(times[0])
                if real < costs.get(name, Decimal("Infinity")):
                    costs[name] = real
                    pair = re.findall(r"([0-9.]+) user\s+([0-9.]+) sys", data)
                    cpu[name] = tuple(map(Decimal, pair[0])) if len(pair) == 1 else None
    if frozen is not None and set(jobs) != frozen:
        raise ValueError("incomplete job directory")
    if "--cpu" in sys.argv:
        for name in sorted(costs):
            if cpu[name] is not None:
                print(modules[name][0], name, costs[name], *cpu[name], file=sys.stderr)
    print("jobs", len(jobs), sha256("\n".join(jobs).encode()).hexdigest())
    print("group files bytes timed timed_bytes real_s peaks max_RSS_B")
    if "--detail" in sys.argv:
        for name in sorted(costs, key=lambda n: (-costs[n], n)):
            print(modules[name][0], name, costs[name], peaks.get(name, 0), file=sys.stderr)
    groups = defaultdict(dict)
    for name, (group, _, size) in modules.items():
        groups[group][name] = size
    for group, files in sorted(groups.items()):
        timed = files.keys() & costs.keys()
        measured = files.keys() & peaks.keys()
        print(group, len(files), sum(files.values()), len(timed), sum(files[n] for n in timed),
              sum(costs[n] for n in timed), len(measured), max((peaks[n] for n in measured), default=0))


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[3]))
