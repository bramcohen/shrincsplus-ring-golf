"""Numerical bundle plan for a supplied local-edge graph. Does not read Lean sources."""
import csv
from hashlib import sha256
from pathlib import Path
import sys


def ordered(graph):
    result = []
    seen = set()
    for root in ("SecurityBands2752", "SecurityClose2752"):
        stack = [(root, False)]
        while stack:
            name, leaving = stack.pop()
            if leaving:
                result.append(name)
            elif name not in seen:
                seen.add(name)
                stack.append((name, True))
                stack.extend((x, False) for x in reversed(sorted(graph[name])))
    pos = {m: i for i, m in enumerate(result)}
    assert set(pos) == set(graph)
    assert all(pos[x] < pos[m] for m in graph for x in graph[m])
    return result


def solve(order, body, graph, times, max_count, target, level=None):
    groups = []
    group = []
    weight = 0
    for m in order:
        if group and (len(group) == max_count or weight + body[m] > target or
                      (level is not None and (level[group[-1]] != level[m] or
                       sum(times.get(x, 0) for x in group) + times.get(m, 0) > 540))):
            groups.append(group)
            group = []
            weight = 0
        group.append(m)
        weight += body[m]
    groups.append(group)
    where = {m: k for k, group in enumerate(groups) for m in group}
    totals, finish, edges, held, rows = [], [], 0, [], []
    for k, group in enumerate(groups):
        deps = {where[x] for m in group for x in graph[m]} - {k}
        assert all(d < k for d in deps)
        edges += len(deps)
        seconds = sum(times.get(m, 0) for m in group)
        held.append(seconds)
        finish.append(seconds + max((finish[d] for d in deps), default=0))
        totals.append(sum(body[m] for m in group) + sum(len(f"import B{d:03d}\n") for d in deps))
        rows.append(f"B{k:03d}\t{' '.join(group)}\n")
    print(max_count, target, len(groups), edges, sum(totals), max(totals),
          max(map(len, groups)), max(held), max(finish), sha256("".join(rows).encode()).hexdigest())


def main(folder, report):
    graph = {m: d.split() for m, d in (line.split("\t") for line in
                                      (folder / "graph.tsv").read_text().splitlines())}
    with (folder / "sizes.tsv").open() as f:
        size = {r["module"]: int(r["bytes"]) for r in csv.DictReader(f, delimiter="\t")}
    with report.open() as f:
        times = {r["module"]: int(r["seconds"]) for r in csv.DictReader(f, delimiter="\t")}
    order = ordered(graph)
    assert size.keys() == graph.keys()
    imports = {m: sum(8 + len(x.encode()) for x in ds) for m, ds in graph.items()}
    # Retain all nonlocal material, add one anonymous section and end per module.
    body = {m: size[m] - imports[m] + len("section\n\nend\n") for m in order}
    assert min(body.values()) >= 0
    print("modules bytes edges model_import_bytes", len(size), sum(size.values()),
          sum(map(len, graph.values())), sum(imports.values()))
    print("C name overlap and seconds", len(size.keys() & times.keys()), sum(times.get(m, 0) for m in size))
    print("limit target files edges bytes max_file max_count max_seconds span_seconds plan_sha256")
    for limit, target in ((1, 0), (12, 131072), (16, 131072)):
        solve(order, body, graph, times, limit, target)

    start = {}
    for m in order:
        start[m] = max((start[x] + times.get(x, 0) for x in graph[m]), default=0)
    print("by start window")
    for width in [1, 10, 20, 30, 60]:
        level = {m: start[m] // width for m in order}
        print(width, end=" ")
        solve(sorted(order, key=level.get), body, graph, times, 20, 131072, level)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
