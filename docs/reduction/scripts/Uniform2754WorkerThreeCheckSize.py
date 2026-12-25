"""Measure Check rows, rank proposals and Stream list data without writing any tables."""
import argparse
import re
import sys
from collections import Counter
from math import ceil
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeSixInputs import SRC, WIDTHS, weight
from Uniform2754WorkerThreeSixPrefix import (
    A, D, L, advance, boot, ceil_div, degree_rows, dense, settings,
)


def shorten(xs, zero):
    while xs and xs[-1] == zero:
        xs.pop()
    return xs


def display(q, packed):
    """Stream.Proposal.display with innermost Nat literals written in hex."""
    data = []
    for l in range(10):
        rows = []
        for i in range(q - l + 1):
            cells = []
            for g in range(q - l - i + 1):
                group = [packed[l, i, g, a // 2, a % 2] for a in range(4)]
                cells.append(shorten(group, 0))
            rows.append(shorten(cells, []))
        data.append(shorten(rows, []))
    return data


def as_hex(x):
    if isinstance(x, int):
        return hex(x)
    return "[" + ",".join(map(as_hex, x)) + "]"


def measure(q, u, r, masses, tests, due, stats):
    # Repack the individual quotients before clipping, in the order of Intake.read.
    packed = Counter()
    for (k, j, i, g, h, f, m), v in due.items():
        l = k + j
        z = ceil_div(v, A)
        assert z < 1 << 524 and (j >= h or z == 0)
        packed[l, i, g, f, m] += z << (1024 * (k + (l + 1) * h))
    stats["grid_bytes"] += len(as_hex(display(q, packed))) + 1
    for l in range(q + 1):
        for i in range(q - l + 1):
            for g in range(q - l - i + 1):
                for f in range(min(i, 1) + 1):
                    for m in range(min(g, 1) + 1):
                        key = l, i, g, f, m
                        x, y = masses[key], tests[key]
                        assert x < L and y + A <= L and (l <= 9 or not y)
                        size = len(f"{u} {r} {l} {i} {g} {f} {m} {x} {y}\n")
                        stats["rows"] += 1
                        stats["bytes"] += size
                        stats["dot_rows"] += l <= 9
                        if x or y:
                            stats["nonzero"] += 1
                            stats["sparse_bytes"] += size
                        if packed[key]:
                            stats["proposals"] += 1
                            stats["nat_bytes"] += (packed[key].bit_length() + 7) // 8
    assert all(v == 0 or k[0] <= 9 for k, v in packed.items())


def stream19(u):
    stem = f"Uniform2754ChainWarmProofTraceStream{u}Q19"
    return "".join((SRC / f"{stem}{suffix}.lean").read_text()
                   for suffix in ("", *[f"S{r}" for r in range(6)]))


def extra_stage_bytes(q):
    """Append singleton checks and pairs of gross/bill entries, as in Stream Q19."""
    extra = 0
    for l in range(20, q + 1):
        extra += len(f"theorem check0L{l} : List.all [{l}] (part s 0 w0 cached0) = true := by decide +kernel\n")
        extra += len(f" ++ [{l}],check0L{l}")
    maps = (("fineAt0", "gross (eligible w0) s.q", "kept0"),
            ("lowAt0", "gross (reject w1 r0) s.q", "low0"),
            ("billAt0", "bill0", "wild1"))
    for i in range(20, q + 1, 2):
        chunk = f"[{i},{i + 1}]" if i < q else f"[{i}]"
        count = min(2, q + 1 - i)
        for tag, arg, ref in maps:
            name = f"{tag}Block{i // 2}"
            extra += len(f"theorem {name} : List.map ({arg}) {chunk} = "
                         f"({ref}.drop {i}).take {count} := by decide +kernel\n")
            extra += len(f" ++ {chunk},{name}")
    return extra


def projected_source_bytes(q, u, list_bytes):
    source = stream19(u)
    literals = re.findall(r"^def (?:wild[0-6]|kept[0-5]|low[0-5]|fine) := (\[.*\])$", source, re.M)
    assert len(literals) == 20
    static = len(source.encode()) - sum(len(s) + 1 for s in literals)
    # One Setup and six warmStage invocations. The load stays two digits.
    delta = sum(len(str(x)) - len(str(y)) for x, y in zip(settings(u, q), settings(u, 19)))
    return static + list_bytes + 7 * delta + 6 * extra_stage_bytes(q)


def size(q, u):
    stats = Counter()
    lists = {}

    def record(name, row):
        literal = "[" + ",".join(str(row[k]) for k in range(q + 1)) + "]"
        lists[name] = literal
        stats["list_bytes"] += len(literal) + 1
        stats["list_entries"] += q + 1

    def observe(masses, tests, due, lost):
        measure(q, u, r, masses, tests, due, stats)
        record(f"low{r}", lost)

    e, t = settings(u, q)
    assert (e, t) == tuple(ceil(10000 * v / weight(u, q)) for v in (u**q, D))
    w, old = boot(u, q, e, t)
    peak = 0
    for r in range(7):
        gross = Counter()
        for (k, i, g, c, f, m, h), v in w.items():
            assert i >= f
            gross[k] += v
        record(f"wild{r}", old)
        record(f"kept{r}" if r < 6 else "fine", gross)
        if r < 6:
            # The stronger gross condition used by fromSaved.
            bound = max(gross[k] + old[k] for k in range(q + 1))
            assert bound < D
            peak = max(peak, bound.bit_length())
            w, old = advance(u, q, r, t, w, old, observe=observe)
    stats["projected_source_bytes"] = projected_source_bytes(q, u, stats["list_bytes"])
    if q == 19:
        lines = set(stream19(u).splitlines())
        assert stats["projected_source_bytes"] == len(stream19(u).encode())
        for name, literal in lists.items():
            assert f"def {name} := {literal}" in lines, (u, name)
    assert len(lists) == 20
    print(q, u, "max_gross_bits", peak, dict(stats), flush=True)
    degree_rows.cache_clear()
    dense.cache_clear()
    return stats


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("loads", type=int, nargs="+", metavar="Q")
    loads = parser.parse_args().loads
    if len(set(loads)) != len(loads) or not all(19 <= q <= 28 for q in loads):
        parser.error("Choose distinct loads between nineteen and twenty-eight")
    for q in loads:
        total = sum((size(q, u) for u in WIDTHS), Counter())
        assert total["rows"] == 18 * (q + 1) * (2 * q**2 + 4 * q + 3) // 3
        print(q, "total", dict(total), flush=True)


if __name__ == "__main__":
    main()
