"""Emit the conditional Walk port in Lean notation. No proof data are assumed checked."""
import argparse
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from Uniform2754WorkerThreeSixPrefix import settings, weight
from Uniform2754WorkerThreeWalkSum import read_prices

WIDTHS = (16, 32, 64)
NS = "Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752"


def checked_settings(q):
    pairs = []
    for u in WIDTHS:
        w = weight(u, q)
        assert w > 0
        pair = settings(u, q)
        assert pair == tuple(ceil(10000*n/w) for n in (u**q, 2**192))
        for x, n in zip(pair, (u**q, 2**192)):
            assert (x-1)*w < 10000*n <= x*w
        pairs.append(pair)
    return pairs


def terms(q, values):
    t = q-1
    cut = f"cuts{q}"
    if q < 20:
        yield f"def {cut} : Thresholds := settingsAt {t}"
    else:
        entries = ", ".join(f"({a},{b})" for a,b in checked_settings(q))
        yield f"def {cut} : Thresholds := fun i _ => ![{entries}] i"
        for i,u in enumerate(WIDTHS):
            for j in range(6):
                args = f"(setup {cut} {t} {i}) {j}"
                yield (f"theorem pair{q}u{u}j{j} (r : StreamInput {args}) :\n"
                       f"    AtStage {args} := r.sound")
        yield (f"theorem checks{q} (r : ∀ (i : Fin 3) (j : Fin 6),\n"
               f"    StreamInput (setup {cut} {t} i) j.val) :\n"
               f"    Check grid {cut} {t} ∧ ready grid {cut} {t} :=\n"
               f"  assemble {cut} {t} (fun i j => (r i j).sound)")
    for i,(u,n) in enumerate(zip(WIDTHS, values)):
        yield (f"theorem width{q}u{u} (r : Receipt {cut} {t} {i} {n}) :\n"
               f"    widthCost {cut} {t} {i} ≤ {n}/10^9 := r.sound")
    args = "".join(f"\n    (r{i} : Receipt {cut} {t} {i} {n})"
                   for i,n in enumerate(values))
    if q < 20:
        structural = f"  · exact le_of_eq (joined_eq_sum {t} (by decide) (by decide))"
    else:
        args += f"\n    (h : Check grid {cut} {t} ∧ ready grid {cut} {t})"
        structural = (f"  · rw [Sources.joined_large {t} (by decide)]\n"
                      f"    exact entire grid {cut} {t} (flightUpper grid validated {cut} {t} h.1 h.2)")
    a,b,c = values
    yield (f"theorem walk{q}{args} : joined {t} ≤ {a+b+c}/10^9 := by\n"
           f"  refine glue {cut} {t} {a} {b} {c} {a+b+c} (by decide) ?_ "
           f"r0.sound r1.sound r2.sound (by decide +kernel)\n{structural}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--q", type=int, choices=range(6,29))
    args = parser.parse_args()
    prices, _ = read_prices()
    checked_settings(19)
    rows = {q:list(terms(q, prices[q])) for q in range(6,29)}
    out = [s for block in rows.values() for s in block]
    assert sum(s.startswith("theorem pair") for s in out) == 162
    assert sum(s.startswith("theorem width") for s in out) == 69
    assert sum(s.startswith("theorem walk") for s in out) == 23
    assert sum(sum(prices[q]) for q in rows) == 103713886858
    if args.emit:
        note = (HERE.parent/"WalkPort2752.md").read_text()
        header = note.split("```lean\n",1)[1].split("\n```",1)[0]
        assert "namespace "+NS in header
        print(header, *[s for q in rows if args.q in (None,q) for s in rows[q]],
              "end\nend "+NS, sep="\n\n")
    else:
        print("q=6..28: 69 widths, 162 late pairs, 23 loads, 103713886858 billionths")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
