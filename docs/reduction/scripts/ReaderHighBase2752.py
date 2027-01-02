"""Emit 42 restore arms on stdout after checking the complete profile domain."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from ReaderHighGenerate2752 import packed, rows


def main():
    bases = {}
    lines = []
    for q in (17, 28):
        path = f'315d20a4c:src/Uniform2754PairedLowProfile{q}B7Closed2752.lean'
        src = subprocess.check_output(['git', 'show', path]).decode()
        for line in src.splitlines():
            if not line.startswith('  | 0,'):
                continue
            ix, args = line[6:].split(' => restore ')
            d, flag = ix.split(',')
            d = int(d)
            _, n, g, w, mask, z = (int(v, 0) for v in args.split())
            g, rem = divmod(g, 1445 ** (d+1))
            assert not rem and n == 3*(d+1)
            lines.append(f'  | {ix} => restore s {n} {hex(g)} {w} {hex(mask)} {hex(z)}\n')
            v = []
            for j in range(n):
                if (mask >> j) & 1:
                    v.append(g * (z % (1 << w)))
                    z >>= w
                else:
                    v.append(0)
            assert z == 0
            bases[d, int(flag == 'true')] = v
    assert len(lines) == len(bases) == 42
    count = 0
    for q, b, k, d, i, a, s, _ in rows():
        r = (1445 if b == 7 else 2025) ** (k+d+1)
        v = bases[d, i]
        assert 2*sum(a) == r * 16**k * (2*sum(v))
        X = 1 << s
        assert (1+X)*packed(a, s) == r * (15+X**6)**k * ((1+X)*packed(v, s))
        count += 1
    assert count == 444
    sys.stdout.write(''.join(lines))


if __name__ == '__main__':
    main()
