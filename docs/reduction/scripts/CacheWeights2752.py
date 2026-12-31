"""Recover the ordered contents of every cache leaf, including the signed marked checks."""
from functools import cache
from itertools import groupby
import re
import subprocess

base = 'cee444f0abf4f09f2509f38dac20fcf8d441ef0a'
unit = 1 << 136


def read(name):
    return subprocess.check_output(['git', 'show', base + ':src/Alias29' + name + '.lean']).decode()


def pack_terms(name, body):
    packed = 0
    lines = [line for line in body.splitlines() if 'cnt b ' in line]
    for line in reversed(lines):
        m = re.fullmatch(r'  (?:\(if n ≤ ([xyzw]) then )?cnt b (.) (.) (.) (.) \* '
                         r'\((\d+) \* v\^([01])\)(?: else 0\))? \+ \(', line)
        assert m, (name, line)
        cond, *rest = m.groups()
        for a, b in zip(rest, 'xyzw'):
            assert a in ('n', b)
        mask = sum(1 << j for j, a in enumerate(rest[:4]) if a == 'n')
        test = ' xyzw'.index(cond or ' ')
        coeff, power = map(int, rest[4:])
        if coeff == 0:
            continue
        scale = coeff.bit_length()-1
        assert coeff == 1 << scale and scale < 8
        digit = 1 + mask + 16*test + 128*(scale + 8*power)
        assert digit < 4096
        packed = (packed << 12) + digit
    return packed


formula = {}
for text in [read('FastRows'), read('MarkRows')]:
    for name, body in re.findall(r'(?ms)^def (central|front\d\d|back\d\d|mark[ABC]_\d+) (.*?)(?=^def )', text):
        formula[name] = pack_terms(name, body)
alpha = read('Alphabet')


def multi(r, f):
    v = max(0, 2*f*2048-r*2048)
    for j in range(1, 12):
        v += max(0, min(2*f*2048-(r*2048 >> j), (r*4096 >> j)-f*2048)) << (136*j)
    return v


@cache
def table(mark, b):
    name, size, n = {0: ('top',255,9), 1: ('second',255,8),
                     2: ('middle',1445,10), 8: ('last',2025,9)}[b]
    word = int(re.search('def '+name+' : Nat := (0x[0-9a-f]+)', alpha)[1], 16)
    counts = [0]*(n**4)
    for j in range(size):
        idx = sum((1+((word >> (16*j+4*t)) & 15))*n**t for t in range(4))
        counts[idx] += 1
    for t in range(4):
        step = n**t
        for j in range(step, n**4):
            if j//step % n:
                counts[j] += counts[j-step]
    diff = counts[:] if mark else [multi(size, f) for f in counts]
    for t in range(4):
        step = n**t
        for j in range(n**4):
            if j//step % n < n-1:
                diff[j] -= diff[j+step]
    return n, counts, [(j, v) for j, v in enumerate(diff) if v]


def check(schedule=None):
    hits = re.findall(r'\.entry ⟨(true|false),([0-9,]+)⟩ \((0x[0-9a-f]+):Int\)', read('CachedRows'))
    rows = [((flag == 'true', *map(int, s.split(','))), int(v, 16)) for flag, s, v in hits]
    assert len(rows) == 978
    for (mark, b, s, m), entries in groupby(rows, lambda p:p[0][:4]):
        n, counts, live = table(mark, b)
        names = ([f'markC_{m}', f'markA_{s}{m}', f'markB_{s}{m}'] if mark else
                 ['central', f'front{s}{m}', f'back{s}{m}'])
        fs = [formula[name] for name in names]
        terms = []
        for i, d in live:
            coords = [i//n**j % n for j in range(4)]
            values = []
            for packed in fs:
                val = 0
                while packed:
                    item = (packed & 4095)-1
                    packed >>= 12
                    test = (item >> 4) & 7
                    if test and coords[test-1] != n-1:
                        continue
                    idx = sum((n-1 if item & (1<<j) else x)*n**j for j, x in enumerate(coords))
                    val += counts[idx] << (((item >> 7) & 7) + (136 if mark else 1632)*(item >> 10))
                values.append(val)
            terms.append((d, *values))
        if schedule:
            schedule(275*mark+25*b+5*s+m, list(entries), terms)
            continue
        for query, expected in entries:
            k, a, c = query[4:]
            total = sum(d*x**k*y**a*z**c for d, x, y, z in terms)
            assert total == expected, query
    print(len(rows), 'ordered entries verified')


if __name__ == '__main__':
    check()
