"""Emit a one-band ratesF timing probe from grouped tariff literals.

python3 -I -B docs/reduction/scripts/InteriorSlotState2752.py 21 4 1 0 GROUPS.lean
The final three numeric arguments are e, j and the triple bit. The fixture
uses u = 16. See InteriorSlotState2752.md for the format and scope.
"""
import argparse
import ast
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from InteriorSlotCost2752 import F


def descriptors(path, cover):
    values = {}
    for line in path.read_text().splitlines():
        match = re.fullmatch(r'def [Gg](\d+) : Grouped := \.inl (.*)', line)
        if match is None:
            continue
        c = int(match[1])
        assert c not in values
        n, rows = ast.literal_eval(match[2])
        assert n in (77, 82, 87, 93)
        assert isinstance(rows, tuple) and len(rows) == 15
        for row in rows:
            assert isinstance(row, tuple) and len(row) == 10
            assert all(type(x) is int and x >= 0 for x in row)
        values[c] = (n, rows)
    assert set(cover) <= values.keys()
    for c in sorted(set(cover)):
        print(f'def g{c} : Grouped := .inl {values[c]}')
    print('def lookup (c : Nat) : Grouped :=')
    for c in sorted(set(cover)):
        print(f'  if c = {c} then g{c} else')
    print('  .inr ([],[])')


def emit(q, e, j, triple, groups, quick):
    cover = list(F.P.P.F.coverage(q)[:36])
    direct = [(v.numerator, v.denominator) for v in F.P.P.allowances(triple)]
    ref = F.P.rates(16, q, e, j, triple, cover_price=F.price)
    slots = [list(map(tuple, row)) for row in ref.slots]
    mod, fn = ("RatesN", "ratesN") if quick else ("RatesRuntime", "ratesF")
    print(f"""import Uniform2752InteriorBand{mod}
import Uniform2752InteriorBandTariffCheck

namespace ForwardTiming
open Uniform2752InteriorBandRates Uniform2752InteriorBandPrice
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000""")
    descriptors(groups, cover)
    print(f"""def arg : Inputs :=
  ⟨16,{q},{e},{j},{str(triple).lower()},{direct},{cover},fun _ => ⟨[],[]⟩,
    fun g => if g then Uniform2752InteriorBandTransportCheckG.FG
    else Uniform2752InteriorBandTransportCheck.FN⟩
def agrees (r : Rates) : Bool :=
  r.slots == {slots} &&
  r.arrivals == {list(map(list,ref.arrivals))} &&
  r.front == {list(map(tuple,ref.front))} &&
  r.guard == {list(ref.guard)}
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
theorem warm : (1:Nat) + 2 = 3 := by decide +kernel
theorem measured :
    agrees ({fn} {{}} Uniform2752InteriorBandTariffCheck.PK arg lookup) = true := by decide +kernel
#print axioms measured
end ForwardTiming""")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('q', type=int, choices=range(4, 29))
    p.add_argument('e', type=int)
    p.add_argument('j', type=int, choices=range(1, 28))
    p.add_argument('triple', type=int, choices=(0, 1))
    p.add_argument('groups', type=Path)
    p.add_argument('--quick', action='store_true', help='use the shared four-product short evaluator')
    args = p.parse_args()
    assert args.e >= 0
    emit(args.q, args.e, args.j, bool(args.triple), args.groups, args.quick)
