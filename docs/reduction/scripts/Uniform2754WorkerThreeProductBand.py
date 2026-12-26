"""Replay both Product columns at both clipping orders using separate lane integers."""

from argparse import ArgumentParser
from fractions import Fraction as Q
import gc
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeProductPage as P
import Uniform2754WorkerThreeProductRank as R
from Uniform2754WorkerThreeProductPairs import cells


def grids(root):
    out = []
    for stem in ("CandidatePinnedBounds", "CandidateOrdinaryTables"):
        table = {}
        for line in (root / (stem + ".txt")).read_text().splitlines():
            q, u, x, y = line.split()
            key = int(q), int(u)
            assert key not in table
            table[key] = Q(x), Q(y)
        assert len(table) == 84
        out.append(table)
    return out


def run(root):
    ref = grids(root) if root is not None else None
    linear = R.L.survivors()
    rows = {}
    for shape in range(6):
        rows.update(R.shape_rows(shape, linear))
    assert R.L.digest(rows) == R.EXPECTED
    groups = P.index(rows)
    print("Detailed edges", len(rows), flush=True)
    records = {}
    for q, u in cells():
        vals, radii = P.S.scalar(q, u, linear)
        f = P.evaluators(q, u, vals, radii, groups)
        results = f(False), f(True)
        del f
        gc.collect()
        assert results[0][1] == results[1][1]
        assert results[1][0] <= results[0][0] <= results[0][1]
        for mode, (before, mean, together, changed, gap, n) in enumerate(results):
            assert 0 <= together == before
            if ref:
                assert (before, mean) == ref[mode][q, u], (q, u, mode)
            records[q, u, mode] = [
                *(x for a in (before, mean, together) for x in a.as_integer_ratio()),
                changed,
                gap,
                n,
            ]
        print(
            "Cell",
            q,
            u,
            "changed",
            *(a[3] for a in results),
            "equal reads",
            *(a[0] == a[2] for a in results),
            flush=True,
        )
    assert len(records) == 80
    assert (
        R.L.digest(records)
        == "1b0467867018d109d5d27cfbf9b6f712c0c702c240cecd588e02f54140b2c91e"
    )
    print(
        "Both grids",
        len(records),
        "clipping changes",
        sum(a[-3] for a in records.values()),
        "same reads",
        sum(a[:2] == a[4:6] for a in records.values()),
    )
    print("Page records", R.L.digest(records))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = ArgumentParser()
    parser.add_argument(
        "--grids", type=Path, help="Directory containing both 84-row generator outputs"
    )
    run(parser.parse_args().grids)
