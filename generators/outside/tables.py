"""Integer recurrences for the repair tables. Run via generate.py."""
from functools import cache
from pathlib import Path
import sys

DATA = Path(sys.argv[1])
TEMPLATES = Path(__file__).resolve().parent / "templates"
SCALE = 2**48
TOKENS = [(i, (2*x-1)*h, (2*x+1)*h)
          for i in range(10) for h in [2**(9-i)] for x in range(2**i+1)]


def pack(values, bits=49):
    return sum(v << (bits*i) for i, v in enumerate(values))


def emit(name, template=None, **tables):
    if template is None:
        template = (TEMPLATES / (name + ".in")).read_text()
    for key, values in tables.items():
        rows = values if isinstance(values, str) else "\n".join(
            f"  | {i} => {v}" for i, v in enumerate(values))
        template = template.replace("@" + key + "@", rows)
    Path(f"Uniform2754OutsideTriple{name}.lean").write_text(template)


def transitions(step, offset=0, denom=1):
    # Retain multiplicity, including tokens with identical destinations.
    @cache
    def hits(b):
        return [(i, lo, (hi-offset)*denom) for i, lo, hi in TOKENS
                if lo < offset+b*step//denom+37 and b*step < (hi-offset)*denom]

    @cache
    def moves(b, p):
        return [(i, (end+step-1)//step) for i, lo, end in hits(b)
                if not p or lo >= offset+(p-1)*step//denom+37]
    return moves


whole = transitions(16)


def prices(moves, stop, width, rate, future=False, omit=False):
    denom = 2047 if future else 2048
    seen = set()

    @cache
    def fee(b, p, m):
        if b >= stop or p > b:
            return SCALE
        seen.add((b, p))
        total = sum((15 if future and i == 6 else 1) * fee(j, b+1, m)
                    for i, j in moves(b, p) if not future or i <= 6)
        due = (rate*total+denom-1)//denom
        if m:
            due = max(due, fee(b+4, p, m-1))
        return min(SCALE, due)

    fee(0, 0, 0)
    return [pack(fee(b, p, m) if future or omit or (b, p) in seen else SCALE
                 for p in range(b+1 if omit else width))
            for m in range(5 if omit else 1) for b in range(stop)]


emit("DepleteTable", denseRow=prices(transitions(12), 40, 41, 30))
emit("DepleteWholeTable", wholeRow=prices(whole, 62, 62, 41))
emit("FutureTable", row=prices(whole, 62, 62, 28, future=True))
emit("ExceptionTable", omitRow=prices(transitions(12), 40, 40, 30, omit=True))
for side, start in [("Left", 0), ("Right", 256)]:
    emit("Overlap"+side, wholeRow=prices(transitions(11, start), 67, 67, 30))


def load_band(load):
    moves = transitions(987, denom=23)

    @cache
    def fee(b, s):
        if b >= 12:
            return SCALE
        total = sum(fee(j, j == b+1) for _, j in moves(b, max(1, b) if s else 0))
        return (load*total+2047)//2048

    template = (TEMPLATES / "LoadBandTable16.in").read_text().replace("16", str(load))
    rows = [f"if s then {fee(b, True)} else {fee(b, False)}" for b in range(12)]
    emit(f"LoadBandTable{load}", template, **{f"load{load}Fee": rows})


for load in range(16, 23, 2):
    load_band(load)


@cache
def paths(b, p):
    if b >= 62:
        return 1
    return 64**29 * sum(paths(j, b+1) for _, j in whole(b, p))


rows = []
for p in range(1, 63):
    rows.append(f"  | {p} => match b with")
    for b in sorted({j for _, j in whole(p-1, 0) if j < 62}):
        rows.append(f"    | {b} => {paths(b, p)}")
    rows.append("    | _ => 0")
emit("InteriorPacked", paths="\n".join(rows))
bounds, widths = zip(*(line.split() for line in (DATA / "width.txt").read_text().splitlines()))
emit("InteriorWidth", boundAt=bounds, baseWidth=widths)


reps, indices = [], []
for line in (DATA / "classes.txt").read_text().splitlines():
    r, ix = line.split(" : ")
    reps.append(list(map(int, r.split())))
    indices.append(list(map(int, ix)))

weights = [(1, 1795), (2, 192), (4, 32), (6, 16), (12, 12)]


def fee(b, p, m):
    return SCALE if b+3*m >= 62 else raw(b, indices[b][p], m)


@cache
def raw(b, i, m):
    if b+3*m >= 62:
        return SCALE
    p = reps[b][i]
    total = sum(fee(j, b+1, m) for _, j in whole(b, p))
    due = (26*total+2046)//2047
    return min(SCALE, max([due]+[fee(b+3*u, p, m-u) for u, _ in weights if u <= m]))


@cache
def bill(h, m):
    if m >= 21:
        return SCALE
    if h == 0:
        return fee(0, 0, m)
    return (sum(w*bill(h-1, m+u) for u, w in weights)+2046)//2047


emit("OverlapUnits", indexRow=[pack(ix, 3) for ix in indices],
     reprRow=[pack(r, 6) for r in reps],
     costRow=[pack(raw(b, i, m) for i in range(len(r)) for m in range(21))
              for b, r in enumerate(reps)],
     nReps=list(map(len, reps)),
     billRow=[pack(bill(h, m) for m in range(21)) for h in range(9)],
     cents=[(bill(h, 0)*10**6+SCALE-1)//SCALE for h in range(9)])
