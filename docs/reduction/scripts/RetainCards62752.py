"""Generate short verified table slices for the width-16 load-six tariff."""
from contextlib import redirect_stdout
from functools import cache
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRawSupport62752 import keys, panels, raw, fees
from Uniform2754WorkerThreeMenuRows import front, rear
from Uniform2754WorkerThreeMenuRank import rank

TERMINAL = ("Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam."
            "PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal")
NS = "RetainPacked2752.ColdClip.Input6"


@cache
def requests():
    with redirect_stdout(StringIO()):
        groups = sorted({key for key in panels(keys(16)) if sum(key[:3]) <= 4})
        by_selector = {}
        for k, e, late, off, x, tx in groups:
            c = k + e + late
            calls = by_selector.setdefault((k, e, late, off), set())
            calls.update(fees((r, d, m, c, s, x, tx)
                              for r, d, m, s in raw(k, e, late, off)))
        all_calls = set.union(*by_selector.values())
        minimum = {t: min(n for n, _, _ in front(6, t[0], 6-t[3], t[2], t[1], False))
                   for t in {call[:4] for call in all_calls}}
        active = {call for call in all_calls if call[-1] >= minimum[call[:4]]}
        assert (len(groups), len(all_calls), len(active)) == (885, 16676, 1277)
        return groups, by_selector, minimum, active


def inputs(calls):
    fs, gs, ps = set(), set(), set()
    for d, m, r, b, s, p, y, h, degree in calls:
        fs.add((d, m, r, b))
        ps.update((s, p, y, j) for j in range(s+p+1))
        for v, _ in rank(s, p, y):
            limit = min(6, s+p) if v in (4, 8) else 0
            gs.update((r, limit, v, a) for a in range(6-b-s+1))
    return dict(Front=fs, Rear=gs, Rank=ps)


def contents(kind, key):
    if kind == "Front":
        d, m, r, b = key
        row = front(6, d, 6-b, r, m, False)
        for a in range(b+1):
            for i in range(a+1):
                yield (*key, False, a, i), row.get((a, 0, i), 0)
    elif kind == "Rear":
        r, limit, v, a = key
        row = rear(6, v, limit, 4 if r else 2)
        for e in range(a, 7):
            for i in range(e+1):
                yield (r, limit, v, False, a, e, i), row.get((e, a, i), 0)
    else:
        s, p, y, j = key
        row = rank(s, p, y)
        for v in range(16):
            yield (*key, v), row.get((v, j), 0)


def name(kind, key):
    return kind.lower() + "_".join(map(str, key))


def literal(t):
    return "(" + ",".join(str(x).lower() for x in t) + ")"


def header(imports):
    return "".join("import " + m + "\n" for m in imports) + f"""
namespace {NS}
open {TERMINAL} (tables)
open PriceCache (Cards)
set_option maxHeartbeats 50000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 65536

"""


def block(kind, key):
    label = name(kind, key)
    data = ",\n".join(f"  ({literal(k)},{v})" for k, v in contents(kind, key))
    step = "  rw [readRear_eq]\n" if kind == "Rear" else ""
    return f"""def {label} : List (PriceCache.{kind} × Nat) := [
{data}
]

theorem {label}_eq :
    PriceCache.Valid (PriceCache.read{kind} (tables 6)) {label} := by
{step}  unfold PriceCache.Valid
  decide +kernel

"""


def sources():
    _, _, _, active = requests()
    first = inputs({t for t in active if t[:4] in {(0, 7, 0, 5), (0, 11, 0, 5), (0, 15, 0, 5)}})
    full = inputs({t for t in active if t[3] != 6})
    for kind, keys_all in full.items():
        order = sorted(keys_all, key=lambda t: (t not in first[kind], t))
        for i in range(0, len(order), 12):
            yield f"Retain{kind}Cards{i//12:02}62752", kind, order[i:i+12]


def module(kind, rows):
    base = header(["RetainCards2752", "RetainTableInputs2752"])
    if kind == "Rear":
        base = base.replace("RetainTableInputs2752", "RetainListedRear2752").replace("(tables)", "(tables readRear_eq)")
    return (base +
            "".join(block(kind, key) for key in rows) + f"end {NS}\n")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for mod, kind, rows in sources():
            print(mod, len(rows), len(module(kind, rows)))
    else:
        [(kind, rows)] = [(kind, rows) for mod, kind, rows in sources() if mod == sys.argv[1]]
        print(module(kind, rows), end="")
