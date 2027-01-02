"""Raw source overlap for the three-provider thought experiment."""
from pathlib import Path
import subprocess
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from build import header_imports

PIN = "fd9c27ff721fab7e5b86e1c5c6ff03b93525a128"
roots = ["Uniform2752CertificateReduced", "Images2752"]
graph = {}
with subprocess.Popen(["git", "archive", PIN, "src"], cwd=ROOT, stdout=subprocess.PIPE) as proc:
    with tarfile.open(fileobj=proc.stdout, mode="r|") as archive:
        for member in archive:
            if member.name.endswith(".lean"):
                module = member.name[4:-5].replace("/", ".")
                graph[module] = (member.size, header_imports(archive.extractfile(member).read().decode()))
    assert proc.wait() == 0


def reach(start, blocked=()):
    todo = list(start)
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen or name in blocked or name not in graph:
            continue
        seen.add(name)
        todo.extend(graph[name][1])
    return seen


def size(nodes):
    return sum(graph[name][0] for name in nodes)


heavy = ["Uniform2752HeavyInputs2752"]
late = ["Uniform2752LatePort"]
low = [s for s in graph["Uniform2752CertificateLow"][1] if s.startswith("SourceLow")]
assert len(low) == 4
original = reach(roots)
removed = original - reach(roots, heavy + late + low)
shared = removed.copy()
for group in (heavy, late, low):
    shared -= original - reach(roots, group)
assert (size(removed), size(shared)) == (17756175, 2546169)

prefix = "Uniform2754ChainPrefixProofPooledCore"
pool = "Uniform2754ChainLateProofDpPooledCore"
inc = "Uniform2752LateProductFastDP"
proj = "Uniform2754ChainLateProofDpWeightedCloseCore"
assert graph[prefix][1] == ["Uniform2754ChainPrefixProofFinalCost"]
for narrow in (False, True):
    if narrow:
        graph[prefix][1][:] = ["Uniform2754ChainLateProofSplit"]
    for extra in ([pool], [inc], [proj], [inc, proj], [inc, proj, "LateDirectBillOrder"]):
        back = reach(extra)
        assert back <= original
        print(narrow, extra, size(back & removed), size(shared - back), size(removed - back))
        if extra == [inc, proj]:
            assert shared <= back and size(removed - back) == 10507250
