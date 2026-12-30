"""Measure reversible profile encodings and substitutions in a ranked inventory."""
from pathlib import Path
from math import gcd
import re
import sys


def natural(text):
    """Read only natural literals and the binary concatenation tree."""
    tokens = iter(re.findall(r'catHex|0x[0-9a-fA-F]+|[0-9]+', text))

    def parse():
        token = next(tokens)
        if token != 'catHex':
            return int(token, 0)
        shift = int(next(tokens))
        return (parse() << shift) + parse()

    answer = parse()
    assert next(tokens, None) is None
    return answer


def profiles(root):
    for f in sorted(root.glob('Uniform2754PairedLowProfile*B[79].lean')):
        src = f.read_text()
        high = src.split('def high : Table :=')[1].split('\ndef ', 1)[0]
        rows = re.findall(r'^  \| (\d+),(\d+),(true|false) => \((\d+),(.+)\)$', high, re.M)
        assert len(rows) == high.count('=> (') - 1
        size = len(" fun k d i =>\n  match k,d,i with\n  | _,_,_ => (0,0)")
        pairs = nonzero = 0
        for k, d, tag, cap, tree in rows:
            t = int(k) + int(d)
            s = 365 + 20*t
            n = (t+1)*6
            p = natural(tree)
            fields = [(p >> (s*i)) % (1 << s) for i in range(n)]
            assert p < 1 << (s*n) and sum(fields) == int(cap)
            assert fields[::2] == fields[1::2]
            vals = fields[::2]
            g = gcd(*vals) or 1
            quot = [v//g for v in vals]
            mask = sum(1 << i for i, v in enumerate(vals) if v)
            width = max(1, max(quot).bit_length())
            z = sum(v << (i*width) for i, v in enumerate(filter(bool, quot)))
            copy = z
            out = 0
            for i in range(n//2):
                if mask >> i & 1:
                    out += (copy % (1 << width))*g*(1+(1 << s)) << (2*i*s)
                    copy >>= width
            assert out == p and not copy
            pairs += len(vals)
            nonzero += mask.bit_count()
            size += len(f'  | {k},{d},{tag} => restore {s} {n//2} {hex(g)} {width} {hex(mask)} {hex(z)}\n')
        exact = 0
        for label, flag in [('low', 'false'), ('wide', 'true')]:
            body = src.split(f'def {label} : Table :=')[1].split('\ndef ', 1)[0]
            args = f'registered 16 {f.stem[-1]} k d {flag} i'
            exact += len(body) - len(f' fun k d i => (capital {args}, slab {args})')
        print(f.stem, len(rows), pairs, nonzero, len(high), size, len(high) - size, exact)


if __name__ == '__main__':
    profiles(Path(sys.argv[1]))
