"""Generate a single parameterized 44-slot Lean timing probe.

Run python3 -I -B docs/reduction/scripts/InteriorSlotShared2752.py > Shared.lean
See InteriorSlotCost2752.md for assumptions and scope.
"""
import io
import math
import re
import sys
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import InteriorSlotStream2752 as S
from InteriorSlotStream2752 import P, digit, expr, maxlist, pack, plus, reduce

rep = pack([1]*8)
refs = re.compile(r'\b(?:[odl]\d+|(?:dot|sh|w)\d+_\d+)\b')


def emit(name, body):
    param = "_B" if body == "0" else "B"
    print(f"def {name} ({param} : Band) : Nat := " + refs.sub(r'(\g<0> B)', body))


def donor(i):
    return f'd{i}' if 0 <= i < 36 else '0'


def mask(b, i):
    lag = b - i//4
    return pack([1 if not 1 <= lag <= 3 else (f >> (lag-1)) & 1 for f in range(8)])


def short(i):
    groups = [[], []]
    for k in range(4):
        if k <= i:
            groups[i//4-(i-k)//4].append(f'N{k} {donor(i-k)}')
    for k, terms in enumerate(groups):
        emit(f'dot{i}_{k}', plus(terms) if terms else '0')
    for k, z in enumerate([f'dot{i}_0', f'dot{i}_1', f'(Nat.add dot{i}_0 dot{i}_1)']):
        emit(f'sh{i}_{k}', reduce(z, 48))


def circuit():
    print('structure Band where\n  j : Nat\n  bias : Nat → Nat\n  price : ' + ' → '.join(['Nat']*12))
    seen = set()
    made = set()

    def site(b, s):
        key = f'w{b}_{s}'
        if key in seen:
            return key
        seen.add(key)
        terms = [f'{rep} * offset']
        if s >= 10:
            i = s-10
            if i not in made:
                short(i)
                made.add(i)
            a, c = mask(b, i), mask(b, i-4)
            d = donor(i)
            terms += [f'({digit(d,0,32)} + 3*{digit(d,1,32)})*{a}',
                      f'{digit(donor(i-1),1,32)}*{mask(b,i-1)}']
            terms += [f'{m}*sh{i}_{k}' for k, m in enumerate([a & ~c,c & ~a,a & c]) if m]
            for k in range(6):
                v = i-4-k
                if 0 <= v < 36:
                    terms.append(f'{digit("l"+str(v),k)}*{mask(b,v)}')
        body = expr(f'({plus(terms)} >>> 20) &&& {rep*(2**28-1)}')
        emit(key, f'\n  let offset := B.bias {s}\n  if offset = 0 then 0 else {body}')
        return key

    skip = pack([(2**88 << 17)+65536]*8,112) << 320
    print('def before (count x y : Nat) : Nat :=')
    print(f'  let vec := if count = 2 then {pack([2**24]*2,32)} else Nat.shiftLeft count 57')
    for f in range(8):
        print(f'  let m{f} := ' + maxlist([expr(digit(z,f)) for z in ['x','y']]))
    pairs = [f'((m{f} * count <<< 89) + m{f}) <<< {320+112*f}' for f in range(8)]
    print('  ' + expr('vec + '+plus(pairs)))
    for t in range(44):
        xs = [site(t//4,s) for s in range(t,min(46,t+10))]
        if t < 36:
            count = f'Nat.add (if B.bias {t} = 0 then 0 else 1) (if B.bias {t+1} = 0 then 0 else 1)'
            emit(f'o{t}', f'\n  if B.j = {t} then {skip}\n  else if {t} < B.j then before ({count}) {xs[0]} {xs[1]}'
                 + f'\n  else ord (B.price {t}) ' + ' '.join(xs))
            emit(f'd{t}', expr(f'o{t} &&& {2**320-1}'))
            emit(f'l{t}', reduce(f'(L0 d{t})',8,6))
        else:
            lines = ['']
            for f in range(8):
                vs = [expr(digit(x,f)) for x in xs]
                lines += [f'let a{f} := '+maxlist(vs[2:]),
                          f'let c{f} := Nat.add (fin{44-t} a{f}) (Nat.shiftLeft (Nat.add {vs[0]} {vs[1]}) 72)',
                          f'let m{f} := max a{f} (max {vs[0]} {vs[1]})']
            lines.append(expr(plus(f'((c{f} <<< 17) + m{f}) <<< {320+112*f}' for f in range(8))))
            emit(f'o{t}', '\n  '.join(lines))
    emit('output', expr(plus(f'o{i} <<< {1216*i}' for i in range(44))))


def samples():
    base, direct, cover = P.basic(16,21), P.allowances(False), P.F.coverage(21)
    print('def tariffAt (t : Nat) :=')
    for t,c in enumerate(cover):
        print(f'  if t = {t} then price{c} else')
    print(f'  price{cover[0]}')
    checks = []
    for j in [1,15,27]:
        print(f'def offset{j} (s : Nat) : Nat :=')
        for s in range(46):
            if base[s]:
                v = base[s] + 4*(s>=11) + 2*(11<=s<=14)
                if 10 <= s-j <= 19:
                    v += direct[s-j]
                print(f'  if s = {s} then {math.ceil(v*2**25)+2**20-1} else')
        print('  0')
        buf = io.StringIO()
        sys.argv[1:] = [str(j)]
        with redirect_stdout(buf):
            S.gen()
        expected = buf.getvalue().split(' = ')[-1].split(' :=')[0]
        assert expected.startswith('0x')
        checks.append(f'theorem shared{j} : output ⟨{j},offset{j},tariffAt⟩ = {expected} := by decide +kernel')
    print('set_option profiler true\n' + '\n'.join(checks) + '\nend Timing')


if __name__ == '__main__':
    out = io.StringIO()
    with redirect_stdout(out):
        print(S.mkprice())
        S.calls()
        circuit()
        samples()
    print(out.getvalue().replace('max ', 'mxNat ').replace('namespace Timing',
          'namespace Timing\ndef mxNat (a b : Nat) := Nat.add (Nat.sub a b) b'))
