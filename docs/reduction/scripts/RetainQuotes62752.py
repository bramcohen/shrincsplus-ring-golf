"""Bundle the outstanding width-16 tariff proofs into small Lean modules."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRates62752 import (order, terms, amount, emit_price, requests, header,
                              INITIAL, NS, ROLLING, literal)


@cache
def bundles():
    points = [(i, n, t) for i, k in enumerate(order()) if i and k not in INITIAL
              for n, t in enumerate(terms(k))]
    assert len(points) == 1250
    return [points[i:i+20] for i in range(0, len(points), 20)]


def quote_name(b):
    return f"RetainQuotes{b:02}62752"


def quote_module(b):
    rows = bundles()[b]
    mins = sorted({f"RetainMinimum{i//12:02}62752" for i, _, _ in rows})
    return (header(mins + ["RetainPanelTree62752"]) + f"open {ROLLING}\n\n" +
            "".join(emit_price(i, n, t) for i, n, t in rows) + f"end {NS}\n")


def panel_name(i):
    k = order()[i]
    return f"rates{k[1]}" if k in INITIAL else f"quotePanel{i}"


def panel(i):
    k = order()[i]
    assert i and k not in INITIAL
    args = " ".join(map(str, k))
    m = requests()[2][k]
    ts = terms(k)
    label = panel_name(i)
    parts = []
    if ts:
        rows = ",\n".join(f"  ({literal(t[4:])},{amount(t)})" for t in ts)
        parts.append(f"""def points{i} : Batch Rates.Point := [
{rows}
]

private theorem collectPanel{i} (tar : Tariff)
""")
        for n, t in enumerate(ts):
            more = " ".join(map(str, t))
            parts.append(f"    (h{n} : tar {more} = {amount(t)})\n")
        parts.append(f"""    : PriceCache.Valid (Rates.price tar {args}) points{i} := by
  unfold points{i}
""")
        for n in range(len(ts)):
            parts.append(f"  refine ColdJoin.First.prepend ?_ ?_\n  · exact h{n}\n")
        parts.append("  rfl\n\n")
        proof = f"points{i} (collectPanel{i} _\n    " + "\n    ".join(
            " ".join(f"price{i}_{j}" for j in range(n, min(n+6, len(ts))))
            for n in range(0, len(ts), 6)) + ")"
    else:
        proof = "[] (by rfl)"
    parts.append(f"""noncomputable def {label} : Rates priced6 := by
  refine Rates.panel {args} {m} ?_ {proof}
  intro s p y h D hD
  exact Low.price_zero 6 {m} _ _ _ _ _ _ _ _ _ _ _ hD minimum{i}

""")
    return "".join(parts)


def pack_indices():
    current = []
    count = 0
    for i, key in enumerate(order()):
        if i == 0 or key in INITIAL:
            continue
        size = len(terms(key))
        if current and (count+size > 80 or len(current) >= 12):
            yield current
            current = []
            count = 0
        current.append(i)
        count += size
    if current:
        yield current


def pack_name(n):
    return f"RetainPricePack{n:02}62752"


def pack_module(n):
    indices = list(pack_indices())[n]
    mods = ["RetainSample00162752"]
    mods.extend(sorted({f"RetainMinimum{i//12:02}62752" for i in indices}))
    mods.extend(quote_name(b) for b, terms_b in enumerate(bundles())
                if any(i in indices for i, _, _ in terms_b))
    return (header(mods) + "open RetainBatch2752\n\n" +
            "".join(panel(i) for i in indices) + f"end {NS}\n")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for i, b in enumerate(bundles()):
            print(quote_name(i), len(b))
        for i, group in enumerate(pack_indices()):
            print(pack_name(i), *group)
    elif sys.argv[1] == "quotes":
        print(quote_module(int(sys.argv[2])), end="")
    elif sys.argv[1] == "pack":
        print(pack_module(int(sys.argv[2])), end="")
    else:
        raise SystemExit("expected quotes or pack")
