"""Compare projected source and timing manifests. No Lean invocation."""
import csv
from pathlib import Path
import sys


def table(path):
    with path.open(encoding="utf-8", newline="") as stream:
        yield from csv.DictReader(stream, delimiter="\t")


def check(folder, report):
    sizes = list(table(folder / "sizes.tsv"))
    names = {r["module"] for r in sizes}
    assert len(names) == len(sizes)
    graph = {}
    for line in (folder / "graph.tsv").read_text().splitlines():
        name, deps = line.split("\t")
        assert name not in graph
        graph[name] = deps.split()
    assert names == set(graph)
    for root in ("SecurityBands2752", "SecurityClose2752"):
        print(root, *graph[root])
    redirects = list(table(folder / "redirects.tsv"))
    for row in redirects:
        assert row["new"] in graph[row["caller"]]
        assert row["old"] not in names
    print("redirects callers old new", len(redirects),
          *(len({r[k] for r in redirects}) for k in ("caller", "old", "new")))
    timed = [r for r in table(report) if "ChainBins" in r["module"]]
    overlap = [r for r in timed if r["module"] in names]
    assert len({r["module"] for r in timed}) == len(timed)
    print("ChainBins projected timed seconds overlap",
          sum("ChainBins" in n for n in names), len(timed),
          sum(int(r["seconds"]) for r in timed), len(overlap))
    print("source", sum(int(r["bytes"]) for r in sizes))


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
