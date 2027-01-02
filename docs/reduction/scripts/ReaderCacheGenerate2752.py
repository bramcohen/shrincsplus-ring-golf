"""Rebuild Alias29 cache integers through small polynomial products."""
import collections
import re
import sys
import subprocess
from functools import cache
from hashlib import sha256
from itertools import product, groupby
from pathlib import Path


def source(m):
    return subprocess.check_output(['git', 'show', '315d20a4c:src/Alias29' + m + '.lean']).decode()

body = source('CachedRows')
entries = re.findall('\\.entry ⟨(true|false),([\\d,]+)⟩ \\((-?0x[0-9a-f]+):Int\\)', body)
queries = {(m == 'true', *map(int, keys.split(','))): int(z, 16) for m, keys, z in entries}
base = 1 << 136


@cache
def data(b, mark):
    name, n, r = {0: ('top', 8, 255), 1: ('second', 7, 255), 2: ('middle', 9, 1445), 8: ('last', 8, 2025)}[b]
    words = int(re.search('def ' + name + ' : Nat := (0x[0-9a-f]+)', source('Alphabet'))[1], 16)
    points = list(product(range(n + 1), repeat=4))
    a = {p: 0 for p in points}
    for i in range(r):
        p = tuple((1 + (words >> 16 * i + 4 * j & 15) for j in range(4)))
        a[p] += 1
    for j in range(4):
        for p in points:
            if p[j]:
                a[p] += a[p[:j] + (p[j] - 1,) + p[j + 1:]]
    assert a[n, n, n, n] == r

    def multi(f):
        return sum(((max(0, 2 * f * 2048 - r * 2048) if not i else min(max(0, 2 * f * 2048 - (r * 2048 >> i)), max(0, (r * 4096 >> i) - f * 2048))) << 136 * i for i in range(12)))
    d = a.copy() if mark else {p: multi(v) for p, v in a.items()}
    for j in range(4):
        for p in points:
            if p[j] < n:
                d[p] -= d[p[:j] + (p[j] + 1,) + p[j + 1:]]
    return (n, a, [(p, v) for p, v in d.items() if v])

defs = {}
for m in ('FastRows', 'MarkRows'):
    for name, text in re.findall('^def (\\w+) \\(b v x y z w : Nat\\) :=(.*?)(?=^def |^end )', source(m), re.M | re.S):
        terms = re.findall('(?:if n ≤ ([xyzw]) then )?cnt b ([xyzw n]+) \\* \\((\\d+) \\* v\\^(\\d+)\\)', text)
        assert len(terms) == text.count('cnt b '), name
        defs[name] = terms
assert len(entries) == len(queries) == 978
assert all((sum(q[-3:]) <= 6 for q in queries))
assert all((sum((int(term[2]) for term in row)) <= 128 for row in defs.values()))
assert all((int(term[3]) <= 1 for row in defs.values() for term in row))
total = visits = 0
results = {}
counts = collections.Counter()
work = collections.Counter()
digits = collections.Counter()
for key, group in groupby(sorted(queries), lambda q: q[:4]):
    mark, b, s, m = key
    n, a, points = data(b, mark)
    v = base
    names = ['markC_' + str(m), 'markA_' + str(s) + str(m), 'markB_' + str(s) + str(m)] if mark else ['central', 'front' + str(s) + str(m), 'back' + str(s) + str(m)]

    def sums(p):
        cfg = dict(zip('xyzwn', (*p, n)))
        return tuple((sum((a[tuple((cfg[x] for x in args.split()))] * int(c) * v ** int(e) for test, args, c, e in defs[name] if not test or cfg[test] >= n)) for name in names))
    terms = [(val, *sums(p)) for p, val in points]
    group = list(group)
    print(key, len(group), len(terms), flush=True)
    for q in group:
        k, i, j = q[-3:]
        lanes = [0] * 7
        if not mark:
            visits += len(terms)
        for val, A, B, C in terms:
            if k and (not A) or (i and (not B)) or (j and (not C)):
                continue
            # Degree at most six. Coefficients fit in 136 bits.
            z = A ** k * B ** i * C ** j
            if not mark:
                total += 1
                work[b] += 1
            t = 0
            while z:
                digit = z & (base - 1)
                if digit:
                    lanes[t] += val * digit
                z >>= 136
                t += 1
        out = sum((coeff << (t * (136 if mark else 1632)) for t, coeff in enumerate(lanes)))
        results[q] = out
        if not mark:
            counts[b] += 1
            digits[b] += len(hex(out))
        assert out == queries[q], (q, out.bit_length(), queries[q].bit_length())
print(total, visits)
size_bytes = Path(sys.argv[1]).read_bytes()
assert sha256(size_bytes).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
sizes = size_bytes.decode()
evals = {}
for name in re.findall('^Alias29(Eval\\d+)\\t', sizes, re.M):
    for args, z in re.findall('\\bcode ([\\d ]+) = \\((0x[0-9a-f]+):Int\\)', source(name)):
        q = (False, *map(int, args.split()))
        assert q not in evals
        evals[q] = int(z, 16)
assert evals == {q: v for q, v in results.items() if not q[0]}
assert len(evals) == 396 and sum(digits.values()) == 886473
print(counts, digits, work)
print(sha256(''.join((f'{q} {hex(v)}\n' for q, v in sorted(results.items()))).encode()).hexdigest())
