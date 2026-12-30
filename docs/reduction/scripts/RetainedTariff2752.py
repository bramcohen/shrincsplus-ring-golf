"""Encode and check the 612 tariffs for the width 32, load 29 calculation."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainedCompact2752 import B, ENDS, PREVIOUS, early
from RetainedQuoteReplay2752 import large


def encode(values, width, count):
    assert len(values) == count
    packed = sum(x << (width*i) for i, x in enumerate(values))
    mask = (1 << width) - 1
    assert all((packed >> (width*i)) & mask == x for i, x in enumerate(values))
    return packed


def cases():
    first = next(i for i, v in enumerate(early.prices.basic(32, 29)) if v)
    assert first == 6 and B.U == 32 and B.COST == 2**88
    for end in ENDS:
        for j in range(36):
            for triple in (False, True):
                if triple and j < 4:
                    continue
                r, rates, guards, prices, _, _ = early.prices.dated(32, 29, end, j, triple)
                if j >= 26:
                    guards = tuple(x + large.extra(j, triple) for x in guards)
                front = early.sieve.upper(29, r, max(0, first-j-1), triple)
                # The triple case returns only the three potentially nonzero entries.
                assert len(front) <= 7
                front = tuple(front) + (0,) * (7 - len(front))
                blocks = [B.ceildiv(max(row[4*z:4*z+4]), 32)
                          for z in range(11) for row in rates]
                assert max(blocks) <= 120 and max(prices[:44]) <= 2**88
                assert sum(front) <= 2**224 and max(guards) <= 227
                assert all(bool(rates[3][i]) == (6 <= i) for i in range(44))
                for z in range(11):
                    for f in range(8):
                        p = blocks[4*z+f//2]
                        bound = max(rates[f//2][4*z:4*z+4])
                        assert bound <= 32*p and (bound+31)//32 == (32*p+31)//32 == p
                yield (end, j, int(triple)), (
                    encode(blocks, 7, 44), encode(prices[:44], 89, 44),
                    encode(guards, 8, 2), encode(front, 225, 7))


def index():
    for e in ENDS:
        print(f'def rates{e} (j : ℕ) (b : Bool) : Raw :=')
        for j in range(36):
            x = f'a{e}_{j}_0'
            val = f'(if b then a{e}_{j}_1 else {x})' if j >= 4 else x
            print(f'  if j = {j} then {val} else' if j < 35 else f'  {val}')
        print()
    print('def rates (e : ℕ) : ℕ → Bool → Raw :=')
    for e in ENDS[:-1]:
        print(f'  if e = {e} then rates{e} else')
    print(f'  rates{ENDS[-1]}\n')


def directions(rows):
    index()
    values = sorted((e, j, b, p, h, l) for r in rows for p, e, j, b, h, l in r["cases"]
                    if p == PREVIOUS[e])
    assert [(e, j, b) for e, j, b, *_ in values] == [
        (e, j, b) for e in ENDS for j in range(36) for b in (0, 1) if not b or j >= 4]
    for e, j, b, p, h, l in values:
        label = f"{e}_{j}_{b}"
        q = f"(rates {e} {j} {str(bool(b)).lower()}).sharedQuote {j}"
        print(f"""theorem upper{label} :
    {q} true {e} =
      {h} := by decide +kernel

theorem lower{label} :
    (if ({e} : ℕ) = 1 then 0 else {q} false {p}) =
      {l} := by decide +kernel
""")


def checks():
    for e in ENDS:
        for j in range(36):
            for b in range(1 + int(j >= 4)):
                label = f"{e}_{j}_{b}"
                print(f"""theorem certificate{label} : Certified {e} {j} {str(bool(b)).lower()} := by
  refine from_checked upper{label} lower{label} ?_ ?_ ?_
  · decide +kernel
  · unfold Raw.Valid
    decide +kernel
  · decide +kernel
""")


def close():
    for e in ENDS:
        print(f'''theorem bucket{e} (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified {e} j b := by
  interval_cases j <;> cases b''')
        for j in range(36):
            print(f'  · exact certificate{e}_{j}_0')
            if j < 4:
                print(f'  · exact False.elim ((show ¬ supported 1 {j} true by unfold supported; decide) hb)')
            else:
                print(f'  · exact certificate{e}_{j}_1')
        print()
    print('''theorem all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth 1 29))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) :
    Certified e j b := by
  have h : e ∈ ({1,2,3,4,5,8,13,20,33} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth 1 29) = ({1,2,3,4,5,8,13,20,33} : Finset ℕ)
      by decide +kernel) ▸ he
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl''')
    for e in ENDS:
        print(f'  · exact bucket{e} j hj b hb')


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--checks", action="store_true",
                        help="emit the Lean budget proof for each supported pair")
    parser.add_argument("--directions", action="store_true",
                        help="emit the Lean index and both scalar checks for every pair")
    args = parser.parse_args()
    if args.directions:
        from RetainedIntervals2752 import replay
        directions(replay(early.weights()[32, 29]))
        return
    if args.checks:
        checks()
        close()
        return
    data = dict(cases())
    assert len(data) == 612
    fronts = dict.fromkeys(x[-1] for x in data.values())
    names = {x: f"front{i}" for i, x in enumerate(fronts)}
    if args.lean:
        for x, name in names.items():
            print(f"def {name} : ℕ := {hex(x)}")
        for (e, j, b), (p, h, g, v) in data.items():
            print(f"def a{e}_{j}_{b} : Raw := ⟨{hex(p)}, {hex(h)}, {hex(g)}, {names[v]}⟩")
    else:
        print(len(data), "tariffs,", len(fronts), "distinct front vectors")
        print("all", 88*len(data), "block prices preserved")


if __name__ == "__main__":
    main()
