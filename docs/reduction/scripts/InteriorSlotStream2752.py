"""Time a streaming 44-slot check. Pass j (1 or 15 for the reported runs).
Run python3 -I -B docs/reduction/scripts/InteriorSlotStream2752.py 1 > Slots.lean
The generated file uses one band (16,21,4,j,false), with fixed rational offsets.
Add --finish for arrivals, fronts and guards. This is a timing test. See InteriorSlotCost2752.md.
"""
import sys, math, ast
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from InteriorSlotCost2752 import F, conv, plus as origplus
P = F.P.P

def table(name):
    f = 'src/Uniform2752InteriorBandTransportCheck' + ('G' if name == 'JG' else '') + '.lean'
    return ast.literal_eval(next((l for l in (HERE.parents[2] / f).read_text().splitlines() if l.startswith('def ' + name + ' '))).split(':= ')[1])
N, G, L = map(table, ['JN', 'JG', 'LN'])
long = [r[i] if i < len(r) else [0] * 8 for i in range(8) for r in L]

def pack(row, w=48):
    return sum((v << i * w for i, v in enumerate(row)))

def digit(n, i, w=48):
    return f'(({n} >>> {i * w}) &&& {2 ** w - 1})'

def expr(s):
    return conv(s)

def plus(ts):
    return origplus(['(' + t + ')' for t in ts])

def decl(name, s):
    print('def ' + name + ' : Nat := ' + s)

def nat(name, s):
    decl(name, expr(s))

def reduce(x, k, stride=1):
    while k > 1:
        k = (k + 1) // 2
        x = f'(h{k * stride} {x})'
    return x

def maxlist(xs):
    if len(xs) == 1:
        return xs[0]
    k = len(xs) // 2
    return '(max ' + maxlist(xs[:k]) + ' ' + maxlist(xs[k:]) + ')'

def calls():
    """Emit the shared packed operations, terminal recurrence and price combiner."""
    for i in [32, 48]:
        for k in [10] if i == 32 else [1, 2, 3, 6, 12, 24, 5, 9, 17, 33, 65]:
            g = pack([2 ** (i - 1)] * k, i)
            name = 'mx' if i == 32 else 'hm' + str(k)
            decl(name + ' (a b : Nat)', '\n  let t := ' + expr(f'({g} + a - b) &&& {g}') + '\n  ' + expr(f'b ^^^ ((a ^^^ b) &&& (t - (t >>> {i - 1})))'))
            if i == 48:
                decl(f'h{k} (z : Nat)', f'{name} ' + expr(f'z &&& {2 ** (i * k) - 1}') + ' ' + expr(f'z >>> {i * k}'))
    for tag, rows in [('L', long), ('N', N), ('G', G)]:
        for j in range(len(rows[0]) // 8):
            nat(tag + str(j) + ' (z : Nat)', plus((f"{pack(c)} * {digit('z', k + 2, 32)}" for k, c in enumerate(list(zip(*rows))[8 * j:8 * j + 8]))))
    for h in range(1, 9):
        print(f'def fin{h} (r : Nat) : Nat :=')
        if h == 1:
            print('  ' + expr('r <<< 72'))
            continue
        print('  let w := r')
        d = 16
        for _ in range(h - 1):
            print('  let w := ' + expr(f'(r <<< {2 * d - 16}) + ((r*w) <<< {d - 15}) + w*w'))
            d *= 2
        print('  ' + expr(f'((w*r <<< 88) + {2 ** (d + 16) - 1}) >>> {d + 16}'))
    ten = ' '.join(('x' + str(i) for i in range(10)))
    ptype = ' → '.join(['Nat'] * 11)
    print(f'def ord (p : {ptype}) ({ten} : Nat) : Nat :=')
    for f in range(8):
        for i in range(10):
            print(f'  let v{i} := ' + expr(digit('x' + str(i), f)))
        y = ['v0', 'v1', 'v9'] + [f'(max v{i} v{i + 1})' for i in range(8, 1, -1)]
        print(f'  let u{f} := p ' + ' '.join((f'(max 32 {z})' for z in y)))
        print(f'  let m{f} := ' + maxlist(['v' + str(i) for i in range(10)]))
        print(f'  let d{f} := ' + expr(f'u{f} &&& {2 ** 320 - 1}'))
    mxs = ['d' + str(i) for i in range(8)]
    while len(mxs) > 1:
        mxs = [f'(mx {a} {b})' for a, b in zip(mxs[::2], mxs[1::2])]
    print('  let z := ' + mxs[0])
    print('  ' + expr('z + (' + plus((f'(((u{f} >>> 320) <<< 17) + m{f}) <<< {320 + 112 * f}' for f in range(8))) + ')'))

def gen():
    """Construct an acyclic circuit and compare all 44 packed outputs."""
    u, q, e, j, tr = (16, 21, 4, int(sys.argv[1]), False)
    assert 1 <= j <= 27
    base = P.basic(u, q)
    direct = P.allowances(tr)
    cover = P.F.coverage(q)

    def d(i):
        return 'd' + str(i) if 0 <= i < 36 else '0'

    def enabled(b, f, i):
        a = b - i // 4
        return not 1 <= a <= 3 or f >> a - 1 & 1

    def mask(b, i):
        return pack([int(enabled(b, f, i)) for f in range(8)])

    def bias(s, guard=False):
        v = base[s] + (e if s >= 11 else 0) + (2 if 11 <= s <= 14 else 0) + (2 * e if guard else 0)
        if 10 <= s - j <= 19:
            v += direct[s - j]
        return math.ceil(v * 2 ** 25) + 2 ** 20 - 1
    R = pack([1] * 8)
    seen = set()

    def site(s, b):
        """One price word holding all eight flags, from earlier donor words."""
        key = f'w{b}_{s}'
        if key in seen:
            return key
        seen.add(key)
        if not base[s]:
            nat(key, '0')
            return key
        terms = [str(R * bias(s))]
        if s >= 10:
            i = s - 10
            if s not in short:
                short.add(s)
                a = [[], []]
                for k in range(4):
                    if i >= k:
                        a[i // 4 - (i - k) // 4].append(f'(N{k} {d(i - k)})')
                for f in [0, 1]:
                    decl(f'dot{i}_{f}', plus(a[f]) if a[f] else '0')
                for f, z in enumerate([f'dot{i}_0', f'dot{i}_1', f'(Nat.add dot{i}_0 dot{i}_1)']):
                    decl(f'sh{i}_{f}', reduce(z, 48))
            a = mask(b, i)
            c = mask(b, i - 4)
            terms.extend([f'({digit(d(i), 0, 32)} + 3*{digit(d(i), 1, 32)}) * {a}', f'{digit(d(i - 1), 1, 32)} * {mask(b, i - 1)}'])
            terms.extend((f'{m} * sh{i}_{k}' for k, m in enumerate([a & ~c, c & ~a, a & c]) if m))
            for k in range(6):
                v = i - 4 - k
                if 0 <= v < 36:
                    terms.append(f"{digit('l' + str(v), k)} * {mask(b, v)}")
        nat(key, f'({plus(terms)} >>> 20) &&& {R * (2 ** 28 - 1)}')
        return key
    short = set()
    for t in range(44):
        if t == j:
            nat('o' + str(t), str(pack([(2 ** 88 << 17) + 65536] * 8, 112) << 320))
        else:
            xs = [site(s, t // 4) for s in range(t, min(46, t + (2 if t < j else 10)))]
            if t < j:
                count = sum((bool(base[z]) for z in (t, t + 1)))
                vec = ([2 ** 24, 2 ** 24] if count == 2 else [0, 2 ** 25 * count]) + [0] * 8
                print(f'def o{t} : Nat :=')
                for f in range(8):
                    print(f'  let m{f} := ' + maxlist([expr(digit(z, f)) for z in xs]))
                print('  ' + expr(str(pack(vec, 32)) + ' + ' + plus((f'((m{f} * {count} <<< 89) + m{f}) <<< {320 + 112 * f}' for f in range(8)))))
            elif t < 36:
                decl(f'o{t}', f'ord price{cover[t]} ' + ' '.join(xs))
            else:
                print(f'def o{t} : Nat :=')
                for f in range(8):
                    vs = [expr(digit(x, f)) for x in xs]
                    print(f'  let a{f} := ' + maxlist(vs[2:]))
                    print(f'  let c{f} := (Nat.add (fin{44 - t} a{f}) (Nat.shiftLeft (Nat.add {vs[0]} {vs[1]}) 72))')
                    print(f'  let m{f} := (max a{f} (max {vs[0]} {vs[1]}))')
                print('  ' + expr(plus((f'((c{f} <<< 17) + m{f}) <<< {320 + 112 * f}' for f in range(8)))))
        if t <= 35:
            nat(f'd{t}', f'o{t} &&& {2 ** 320 - 1}')
            decl(f'l{t}', reduce(f'(L0 d{t})', 8, 6))
    vecs = []

    def observe(q, c, y):
        a, fee = F.price(q, c, y)
        vecs.append(a)
        return (a, fee)
    ref = F.P.rates(u, q, e, j, tr, cover_price=observe)
    chg = ref.slots
    sel = []
    for t in range(36):
        count = sum((bool(base[z]) for z in (t, t + 1)))
        if t < j:
            sel.append(([2 ** 24, 2 ** 24] if count == 2 else [0, 2 ** 25 * count]) + [0] * 8)
        elif t == j:
            sel.append([0] * 10)
        else:
            sel.append(list(map(max, zip(*vecs[8 * (t - j - 1):8 * (t - j)]))))
    assert max(map(max, sel)) < 2 ** 31
    assert all((0 <= v < 2 ** 95 and 0 <= m < 2 ** 17 for row in chg for v, m in row))
    expected = pack([pack(ds, 32) + (pack([(v << 17) + m for v, m in row], 112) << 320) for ds, row in zip(sel + [[0] * 10] * 8, chg, strict=True)], 1216)
    outputs = [f'o{i} <<< {1216*i}' for i in range(44)]
    if '--finish' in sys.argv:
        extras = [digit(site(i, i // 4), f) for f in [1, 3, 5, 7] for i in range(44)]
        cut, stop = 4 * (j // 4) + 11, j + (3 if tr else 10)
        for f in range(8):
            for a, b in [(j+1, min(cut, stop)), (cut, stop)]:
                vs = [expr(digit(site(i, j // 4), f)) for i in range(a, b)]
                name = f'front{f}x{a}'
                decl(name, maxlist(vs) if vs else '0')
                extras.append(f'(({name} + 31) >>> 5)')
        for f in [3, 7]:
            def pick(lag):
                return d(44-lag) if enabled(11, f, 44-lag) else '0'

            name = f'guard{f}'
            decl(name, reduce(plus(f'G{k} {pick(k+9)}' for k in range(5)), 130))
            terms = [name, str(bias(44, True))]
            for n, w, z in [(9, 3, 7), (10, 1, 3), (11, 0, 1)]:
                terms.append(f'{w}*{digit(pick(n),0,32)} + {z}*{digit(pick(n),1,32)}')
            for k in range(6):
                if enabled(11, f, 30-k):
                    terms.append(digit(f'l{30-k}', k))
            extras.append(f'((({plus(terms)} >>> 20) + 31) >>> 5)')
        correct = [v for row in ref.arrivals for v in row]
        correct += [v for pair in ref.front for v in pair] + list(ref.guard)
        assert len(extras) == len(correct) == 194 and max(correct) < 2**16
        expected += pack(correct, 16) << (1216*44)
        outputs.extend(f'({v}) <<< {1216*44+16*i}' for i,v in enumerate(extras))
    print('set_option profiler true')
    print('theorem stream : ' + expr(plus(outputs)) + ' = ' + hex(expected) + ' := by decide +kernel')
    print('end Timing')
from contextlib import redirect_stdout
import io, InteriorSlotCost2752 as I

def mkprice():
    buf = io.StringIO()
    with redirect_stdout(buf):
        I.main(threshold=True)
    out = io.StringIO()
    with redirect_stdout(out):
        I.primitive(buf.getvalue().splitlines())
    return out.getvalue().split('set_option profiler true')[0]
if __name__ == '__main__':
    buf = io.StringIO()
    with redirect_stdout(buf):
        print(mkprice())
        calls()
        gen()
    print(buf.getvalue().replace('max ', 'mxNat ').replace('namespace Timing', 'namespace Timing\ndef mxNat (a b : Nat) := Nat.add (Nat.sub a b) b'))
