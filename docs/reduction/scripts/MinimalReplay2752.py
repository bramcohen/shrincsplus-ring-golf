"""Replay all minimal witnesses from the arc recurrence at the reference revision."""
from ast import literal_eval
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[3]
base = '027fe2d8420f1a2b85bbc220dced730450510188'
arcs = sorted((max(0, 2*x-1)*2**(6-i), min(128, (2*x+1)*2**(6-i)), i, x)
              for i in range(6) for x in range(2**i+1))
assert len(arcs) == 69


def roots(z):
    states = {}

    def value(last, p, used, first=None):
        lo, hi, age, _ = arcs[last-1] if last else (-1, 0, 0, 0)
        acc = [0, 0, 0]
        if (age+1 if hi == 128 else 0) == z and first in (None, 0):
            acc[2] = 1 << (72*(128-hi))
        for j in range(last, len(arcs)):
            a, b, k, _ = arcs[j]
            if max(lo+1, p) > a or b <= hi or (used and k == 0):
                continue
            if first is not None and first != (k+1 if a == 0 else 0):
                continue
            after = states[j+1, hi+1 if last else 0, used or k == 0]
            for e, v in enumerate(after):
                acc[min(k, e)] += v << (72*(129+max(a-hi, 0)))
        return acc

    for j in reversed(range(len(arcs))):
        a, b, _, _ = arcs[j]
        priors = {0} | {h+1 for l, h, _, _ in arcs[:j] if l < a and h < b}
        for p in priors:
            for flag in (False, True):
                states[j+1, p, flag] = value(j+1, p, flag)
    return [value(0, 0, False, a) for a in range(7)]


def sparse(v):
    while v:
        i = (v.bit_length()-1)//72
        c = v >> (72*i)
        yield i, c
        v -= c << (72*i)


def check():
    total = 0
    for z in range(7):
        path = f'src/Uniform2752InteriorBandSieveMinimalTable{z}.lean'
        text = subprocess.check_output(['git', 'show', base + ':' + path], cwd=root).decode()
        old = re.findall(r'^def t(\d)(\d) .* := (.*)', text, re.M)
        assert len(old) == 21
        table = roots(z)
        count = 0
        for a, e, literal in old:
            v = table[int(a)][int(e)]
            pairs = list(sparse(v))
            assert pairs == literal_eval(literal)
            assert all(i < 100000 and 0 < x < 2**72 for i, x in pairs)
            assert sum(x << (72*i) for i, x in pairs) == v
            count += len(pairs)
        print(z, count, max(v.bit_length() for row in table for v in row))
        total += count
    print('entries', total)
    assert total == 29073


if __name__ == '__main__':
    check()
