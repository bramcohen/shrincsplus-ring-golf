"""Run from the repository root with python3 -I -B. Emit counts and exact q=4 margins."""
from fractions import Fraction
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeInteriorCheap as C

bands = C.selected()
flags = local = rows = tests = 0
for x in bands.values():
    j, q = x.j, x.q
    span = range(1, 3 if x.triple else 7)
    marks = 512 if x.previous else 1
    # Count every possible carry, including the six in a triple as a safe upper bound.
    changes = 1 + 2 * sum((j+i)//4 > j//4 for i in range(1, 7))
    tests += 2**q * min(19, q+1) * min(13, q+1)**10 * 512 * marks * changes * 47
    for b in range(11):
        n = 2**min(3, b) if b <= 9 else 4
        flags += n
        local += n * sum((j+i)//4 == b for i in span)
        change = 1 + 2 * sum(j//4 < b <= (j+i)//4 for i in range(1, 7))
        mark = 1 if b in (0, 10) or not x.previous else 2
        rows += n * change * mark * min(q+1, [29, 19, 13][min(b, 2)])
print("bands zero flags free matrices_min matrices_max dispatch_upper tests_upper")
print(len(bands), sum(x.x == 0 for x in bands.values()), flags, local,
      flags + local, flags + 2*local, rows, tests)

cs = {}
section = Path("docs/reduction/InteriorJointClosure2752.md").read_text().split(
    "The exact 75-entry integer table")[1]
for line in section.splitlines():
    if re.match(r"^\| \d+ \|", line):
        row = [int(x.replace(",", "")) for x in re.findall(r"[\d,]+", line)]
        for k in range(3):
            cs[16 << k, row[0]] = row[1 + 2*k]
        if row[0] == 28:
            break
assert len(cs) == 75 and sum(cs.values()) == 2220768243
lam = Fraction(257, 256)
books = {}
for (u, q), cap in sorted(cs.items()):
    group = [x for x in bands.values() if x.u == u and x.q == q]
    rate = C.F.J.weights()[u, q] / (u**q * C.W.ROUND)
    book = rate * sum(x.x for x in group)
    books[u, q] = book
    if book < lam * cap:
        print("ceiling inconclusive", u, q, float(book - lam * cap))
    if q == 4:
        ys = [x.compute(C.PROFILES["affine"]) for x in group]
        cost = sum(ys) * rate
        peak = max((Fraction(y, x.x), x.j, x.triple, x.e)
                   for x, y in zip(group, ys) if x.x)
        print("u count old affine net peak date triple cap", u, len(ys),
              float(book), float(cost), float(book - lam * cost), float(peak[0]), *peak[1:])
print("old exact book in ticks", float(sum(books.values())))
