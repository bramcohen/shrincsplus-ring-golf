"""Count supported Product checks and compare matching source blobs in a queue report."""
import argparse
import csv
import hashlib
from itertools import product
from math import comb
from pathlib import Path
import re
import subprocess

PREFIX = "Uniform2752FinalPProduct"
REV = "6263f64d0bab010f015a326d050f72f4b62a9686"


def supported(q):
    cap = min(q, 9)
    states = [(k, x, y, h, w)
              for k, x, y, h, w in product(range(cap + 1), repeat=5)
              if k <= 8 and k + x + y + h + w <= cap]
    assert len(states) == comb(cap + 5, 5) - int(cap == 9)
    groups = {(k, x+y, h, w) for k, x, y, h, w in states}
    assert len(groups) == comb(cap + 4, 4) - int(cap == 9)
    return [sum((k >= 1 and x + y + h + w == 0) if j == 0 else
                h + w == 0 if j == 1 else w == 0 if j == 2 else
                True if j in (3, 11) else w in (0, cap - k - x - y - h)
                for k, x, y, h, w in states) for j in range(12)], len(groups)


def read_tsv(path):
    with path.open() as file:
        return list(csv.DictReader(file, delimiter="\t"))


def compare(costs, manifest):
    hashes = {r["module"]: r["sha256"] for r in read_tsv(manifest)}
    report = [r for r in read_tsv(costs) if r["module"].startswith(PREFIX)]
    assert len(report) == len({r["module"] for r in report})
    matches = []
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for r in report:
            name = r["module"]
            if not re.fullmatch(r"[A-Za-z0-9_]+", name):
                raise ValueError(name)
            proc.stdin.write(f"{REV}:src/{name}.lean\n".encode())
            proc.stdin.flush()
            _, kind, size = proc.stdout.readline().split()
            assert kind == b"blob"
            data = proc.stdout.read(int(size))
            assert proc.stdout.read(1) == b"\n"
            if hashlib.sha256(data).hexdigest() == hashes[name]:
                matches.append(r)
        proc.stdin.close()
        assert proc.wait() == 0
    for title, rows in (("all", report), ("matched", matches)):
        print(title, len(rows), sum(int(r["seconds"]) for r in rows),
              max(float(r["peak_GB"]) for r in rows),
              sum(r["rc_ok"] != "True" for r in rows))
    for r in matches:
        if float(r["peak_GB"]) > 10:
            print("peak above 10", r["module"], r["peak_GB"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queue", nargs=2, type=Path, metavar=("COSTS", "MANIFEST"))
    args = parser.parse_args()
    # The specialized 6/16 route is outside the generic fast check.
    totals = [0] * 5
    for q, cells in ((7, 1), (8, 1), (9, 37)):
        hits, groups = supported(q)
        counts = [sum(hits[:11]), sum(hits), hits[11],
                  48 * sum(hits[:11]) + 120 * sum(hits) + 49 * hits[11], groups]
        print("cap", q, "cells", cells, "hits", *hits, "counts", *counts)
        totals = [a + cells * b for a, b in zip(totals, counts)]
    print("total", *totals)
    print("groups sharing widths", totals[-1] - 18 * supported(9)[1])
    if args.queue:
        compare(*args.queue)


if __name__ == "__main__":
    main()
