"""Check the two distinct FinalP cuts and the sizes of their kernel chunks."""
from collections import defaultdict
from pathlib import Path
import re
import subprocess
import sys
import tarfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "tools"))
from build import header_imports

PIN = "27a27266fd559fc0e69faf16868556efc6853f16"
PREFIX = "Uniform2752FinalPProductCell"
STEP = re.compile(PREFIX + r"(\d+)_(\d+)Step\w+")
RANGE = re.compile(r"private theorem ([cs])R_(\d+)_(\d+) : PairBank.navEqRange "
                   r"(\w+) (\d+) (\w+) (\d+) 8 = true := by decide \+kernel")


def inventory():
    graph, sizes, bodies = {}, {}, {}
    with subprocess.Popen(["git", "archive", PIN, "src"], stdout=subprocess.PIPE) as proc:
        with tarfile.open(fileobj=proc.stdout, mode="r|") as archive:
            for member in archive:
                if not member.isfile() or not member.name.endswith(".lean"):
                    continue
                name = member.name[4:-5].replace("/", ".")
                text = archive.extractfile(member).read().decode()
                sizes[name] = member.size
                graph[name] = header_imports(text)
                if STEP.fullmatch(name):
                    bodies[name] = text
        if proc.wait():
            raise RuntimeError("git archive failed")
    return graph, sizes, bodies


def reachable(graph, omit):
    todo = ["Uniform2752CertificateReduced", "Images2752"]
    seen = set()
    while todo:
        m = todo.pop()
        if m not in graph or m in seen or m in omit:
            continue
        seen.add(m)
        todo.extend(graph[m])
    return seen


def main():
    graph, sizes, bodies = inventory()
    live = reachable(graph, set())
    steps = live.intersection(bodies)
    incoming = [(m, x) for m in live - steps for x in graph[m] if x in steps]
    reused = defaultdict(set)
    for m, x in incoming:
        q, u = STEP.fullmatch(x).groups()
        if m != f"{PREFIX}{q}_{u}Data":
            assert u == "16" and m == f"{PREFIX}{q}_32Data"
            reused[int(q)].add(x.split("Step")[1])
    assert reused == {q: {"C", "D1", "D", "E1", "E", "F"} for q in range(12, 26)}
    assert len({m for m, _ in incoming}) == 33
    assert live - reachable(graph, steps) == steps
    rank = "Uniform2752ProductRankPaid"
    slices = {m for m in graph[rank] if "RankCertK_" in m}
    cuts = [slices, {rank}, {"Uniform2752FinalPProductRankSlicesAll"}]
    removed = [live - reachable(graph, cut) for cut in cuts]
    assert removed[0] < removed[1] < removed[2] and steps.isdisjoint(removed[2])
    print("raw B", *(sum(sizes[m] for m in group) for group in [steps, *removed]))

    parts = defaultdict(list)
    blocks = set()
    for m in steps:
        q, u = map(int, STEP.fullmatch(m).groups())
        for line in bodies[m].splitlines():
            if line.startswith("theorem step_block_"):
                key = (q, u, int(line.split()[1].split("_")[-1]))
                assert key not in blocks
                blocks.add(key)
            if not line.startswith(("private theorem sR_", "private theorem cR_")):
                continue
            kind, j, index, bank, depth, expected, start = RANGE.fullmatch(line).groups()
            assert start == index and expected == f"{kind}E_{j}"
            assert bank == (f"cBank_{j}" if kind == "c" else f"bank{j}_{q}_{u}")
            parts[q, u, int(j), kind].append((int(start), int(depth)))
    expected_blocks = {(q, 16, j) for q in range(9, 28) for j in range(11)}
    expected_blocks.update((q, 32, j) for q in range(12, 26) for j in range(5))
    assert blocks == expected_blocks
    assert all((q, u, j) in blocks for q, u, j, kind in parts)
    for q, u, j in blocks:
        for kind in ("c", "s"):
            depth = 5 if kind == "s" else 6
            if kind == "c" and j == 3:
                depth = 7 if q < 11 else 8
            size = 0 if (u, j, kind) == (32, 4, "c") else 2**depth
            actual = parts.get((q, u, j, kind), [])
            assert sorted(actual) == [(i, depth) for i in range(0, size, 8)]
    print(len(steps), "modules", len(incoming), "imports", len(blocks), "blocks",
          len(parts), "groups", sum(map(len, parts.values())), "leaves")


if __name__ == "__main__":
    main()
