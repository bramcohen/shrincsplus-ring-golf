"""Emit a closed arithmetic timing probe for the ordinary slots in one band.

python3 -I -B docs/reduction/scripts/InteriorSlotCost2752.py > /tmp/Slots.lean
This is a timing test, not a proof of tariff normalization.
"""
import ast
from collections import defaultdict
import io
from contextlib import redirect_stdout
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2752InteriorBandTicks as T

F = T.F
W = 160


def plus(ts):
    ts = list(ts)
    while len(ts) > 1:
        ts = [f"({ts[i]} + {ts[i+1]})" if i+1 < len(ts) else ts[i]
              for i in range(0, len(ts), 2)]
    return str(ts[0])


def mult(ts):
    return ' * '.join(ts) or '1'


def rebase(n, d, a):
    mask = (1 << d) - 1
    assert d < W and a >> (d*n) == 0
    return sum(((a >> (i*d)) & mask) << (i*W) for i in range(n))


def emit_tariff(q, c, threshold=False):
    fees, cols = F.tariff(q, c)
    groups = defaultdict(list)
    for (a, w, d), m in fees:
        groups[a].append(str(m) if not d else f"{m} * v{w}^{d}")
    args = ' '.join('v'+str(i) for i in range(8))
    print(f'def price{c} (a b {args} : Nat) : Nat :=')
    parts = []
    for a, terms in groups.items():
        assert all(i >= 6 for i in a)
        parts.append(mult([plus(terms)] + [f'v{i}' for i in a]))
    print('  let fee :=', plus(parts))
    print('  let h := (fee + 11) / 12 + ((a + b) <<< 128)')
    print('  let x0 := max (max v0 v1) (max v2 v3)')
    print('  let x1 := max v4 v5')
    print('  let x2 := v6')
    print('  let x3 := v7')
    for r, (n, d, ls) in enumerate(cols, 1):
        assert n <= 64
        z = plus(mult([hex(rebase(n, d, m))] + [f'x{i}' for i in k]) for k, m in ls)
        print(f'  let z{r} := {z}')
        k = 1 << (n-1).bit_length()
        while k > 1:
            k //= 2
            print(f'  let z{r} := half{k} z{r}')
        print(f'  let den := h * {F.COMMON**r}')
        print(f'  let n{r} := ((z{r} <<< {45*r}) + den - 1) / den')
    if threshold:
        print('  let s := max n1 (rt n4 4)')
        print('  let s := if n3 ≤ Nat.pow s 3 then s else rt n3 3')
        print('  let s := if n2 ≤ Nat.mul s s then s else rt n2 2')
    else:
        print('  let s := max (max (max 1 n1) (rt n2 2)) (max (rt n3 3) (rt n4 4))')
    vals = [f'((({x} <<< 153) + h - 1) / h)' for x in ['a', 'b']]
    vals.extend(f'(({w} * v{i} * s + 1048575) >>> 20)' for i, w in enumerate(F.SHAPE))
    vals.append('((h + 72057594037927935) >>> 56)')
    print('  ' + plus(f'({v} <<< {32*i})' for i, v in enumerate(vals)))


def main(threshold=False):
    calls = []

    def price(q, c, y):
        donors, fee = F.price(q, c, y)
        assert max(donors) < 2**32
        packed = sum(v << (32*i) for i, v in enumerate((*donors, fee)))
        calls.append((c, y, packed))
        return donors, fee

    F.P.rates(16, 21, 4, 1, False, cover_price=price)
    assert len(calls) == 272
    print("""import Init
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
namespace Timing
def update (n k z : Nat) := ((k-1)*z + n/z^(k-1))/k
def rt (n k : Nat) : Nat :=
  let z := 2 ^ ((Nat.log2 n + k) / k)""")
    for _ in range(7):
        print('  let z := update n k z')
    print("""  let y := if z ^ k < n then z + 1 else z
  if n = 0 then 1 else if (y-1)^k < n ∧ n ≤ y^k then y else 0""")
    for k in [1, 2, 4, 8, 16, 32]:
        g = sum(1 << (W*i+W-1) for i in range(k))
        print(f"""def half{k} (v : Nat) :=
  let g := {hex(g)}
  let a := v &&& {hex((1 << (k*W))-1)}
  let b := v >>> {k*W}
  let t := (g + a - b) &&& g
  b ^^^ ((a ^^^ b) &&& (t - (t >>> {W-1})))""")
    for c in sorted(set(c for c, _, _ in calls)):
        emit_tariff(21, c, threshold)
    print('set_option profiler true')
    for t in range(2, 36):
        row = calls[(t-2)*8:(t-1)*8]
        expr = plus('price%d %s' % (c, ' '.join(map(str, y))) for c, y, _ in row)
        print(f'theorem t{t} : {expr} = {sum(k for _, _, k in row)} := by decide +kernel')
    print('end Timing')


OP = {
    ast.Add: 'add', ast.Sub: 'sub', ast.Mult: 'mul', ast.Div: 'div',
    ast.BitXor: 'xor', ast.Pow: 'pow', ast.LShift: 'shiftLeft',
    ast.RShift: 'shiftRight', ast.BitAnd: 'land',
}


def go(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Constant):
        return str(node.value) if node.value < 1000000 else hex(node.value)
    if isinstance(node, ast.BinOp):
        name = OP[type(node.op)]
        return f'(Nat.{name} {go(node.left)} {go(node.right)})'
    raise ValueError(node)


def conv(s):
    """Print arithmetic in the probe as direct Nat primitives."""
    s = s.replace('^^^', '@').replace('^', '**').replace('@', '^')
    s = s.replace('&&&', '&').replace('>>>', '>>').replace('<<<', '<<')
    return go(ast.parse(s, mode='eval').body)


def primitive(lines):
    for line in lines:
        skip = ['max ', 'half', 'rt ', 'update ', 'if ', 'Nat.log2']
        if line.startswith('  let ') and not any(x in line for x in skip):
            a, b = line.split(' := ')
            line = a + ' := ' + conv(b)
        elif line.startswith(('  (', '  b ^^^')):
            line = '  ' + conv(line.strip())
        elif line.startswith('def update'):
            line = line.split(' := ')[0] + ' := ' + conv(line.split(' := ')[1])
        print(line)


if __name__ == '__main__':
    buf = io.StringIO()
    with redirect_stdout(buf):
        main()
    primitive(buf.getvalue().splitlines())
