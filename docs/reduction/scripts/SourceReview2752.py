"""Run with python3 -I -B and the directory of omitted Lean tables."""
import ast
from collections import Counter
from hashlib import sha256
from math import comb
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainSat2752 as sat

tables = Path(sys.argv[1]) if len(sys.argv) > 1 else None
base = 1 << 560


def catalogue(u, b, n):
    prefix = f"Uniform2754ChainRimHistU{u}B{b}N{n}"
    result = {}
    for f in sorted(tables.glob(prefix + "*.lean")):
        for slot, text in re.findall(r"namespace Slot(\d+)\n(.*?)end Slot\1\b", f.read_text(), re.S):
            rows = int(re.search(r"def rows := (0x\w+)", text)[1], 16)
            size, freq = re.search(r"def bucket : Bucket := ⟨(\d+),bins,rows,(0x\w+)⟩", text).groups()
            freq = int(freq, 16)
            hist = Counter()
            for _ in range(int(size)):
                line = []
                for _ in range(3):
                    line.append(rows % 2**20 + base * ((rows >> 20) % 2**20))
                    rows >>= 40
                hist[tuple(line)] += freq % 2048
                freq >>= 11
            assert rows == freq == 0 and int(slot) not in result
            assert sum(hist.values()) <= 2025
            for line in hist:
                sums = [x % base + x // base for x in line]
                assert max(sums) <= 2**19 and 2025 * sum(sums)**28 < base
                if b == 0:
                    assert sums[1:] == [0, 0]
            result[int(slot)] = hist
    assert len(result) == 16
    return [result[i] for i in range(16)]


def digest(books):
    records = [(b, m, *line, r) for b, book in enumerate(books)
               for m, h in enumerate(book) for line, r in sorted(h.items())]
    return sha256(repr(records).encode("ascii")).hexdigest()


def ranks():
    root = sat.roots()
    keys = [(u, b, n) for n in (0, 2) for u, b in [(16, 1), (32, 1), (64, 1), (16, 7)]]
    books = [[Counter({tuple(line): r for r, *line in rows}) for rows in sat.six.book(*key)]
             for key in keys] + [sat.last.hist()]
    if tables is None:
        print(digest(books))
        return
    installed = [catalogue(*key) for key in keys + [(16, 8, 1)]]
    assert books == installed
    print(digest(installed))
    first, second = [catalogue(16, 0, n) for n in (0, 2)]
    for l in range(1, 29):
        def signed(book):
            return sum((-1)**i.bit_count() * sum(r*c**l for (c, _, _), r in h.items())
                       for i, h in enumerate(book))
        a, b = signed(first), signed(second)
        den = 255 * (16*255)**l
        for j in range(l+1):
            for flag, z in enumerate([a % base, b % base - a % base if j < l else 0]):
                assert root[l, j, flag] == sat.up(max(0, z) << 500, den << flag), (l, j, flag)
            a //= base
            b //= base
    print("144 rank histograms and 868 root digits checked")


def prices():
    source = (tables / "Uniform2754RimArithmeticEndExact78.lean").read_text()
    ledger = ast.literal_eval(re.search(r"def candidate78 : Ledger := (\[.*?\]\s*\])", source, re.S)[1])
    lines = []
    replay = sat.terminal_inputs() if "--replay" in sys.argv else None
    for c in range(6):
        row = ledger[c]
        for i in range(29-c):
            a = max(0, row[0])
            assert a == max(0, sum(comb(i, j)*(-256)**(i-j)*ledger[c][j] for j in range(i+1)))
            if replay is not None:
                d = sat.moments.DEN << (8*i)
                t = sat.up(replay[c][i] << 74, d)
                assert a == replay[c][i] and (a << 74) <= d*t
            lines.append(f"{c} {i} {a}\n")
            row = [y-256*x for x, y in zip(row, row[1:])]
    assert len(lines) == 159 and sha256("".join(lines).encode()).hexdigest() == sat.MOMENT_DIGEST
    print("159 price numerators checked")


if tables is not None:
    prices()
ranks()
