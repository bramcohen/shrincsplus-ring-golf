#!/usr/bin/env python3
"""Numerical cross-check of the Incomplete suffix definitions against their C++ sources.

This is evidence that the Lean definitions transcribe the C++ correctly. It proves nothing.

The functions below are a line-by-line port, in exact rationals, of the definitions in
src/Uniform2754IncompleteWord.lean (live, fresh, push, tensorPair, tensor) and
src/Uniform2754IncompleteBlockFold.lean (phi, contract, returns, groupValue, kernel). They are
compared with the binaries built from the C++ sources, which are not in this repository:

    word  RANK_CPP      pack_join_round_rank.cpp, the one-word table
    fold  FOLD_CPP Q    the suffix fold printed by `multi_deep_wide.py cpp`, at load Q
    end   END_CPP CAP   pack_join_incomp_end.cpp, the last two words, at name capacity CAP

`end` ports src/Uniform2754IncompleteEndFold.lean (freshLaw, endDist, repair, wordKernel,
payKernel, guardSeed) and checks both chain36 and chain40. The source fixes the capacity at 28;
the check rebuilds it at a small CAP by replacing that constant (and, for cut 40, applies the
edit that pack_join_incomp_short.py makes), then requires C++ >= exact with a small excess.

Inputs are random dyadic rationals from a fixed seed, so the C++ reads them exactly. `word`
requires C++ >= exact (the C++ rounds upward) with a small relative excess; `fold` requires a
relative difference below 1e-9 (that source rounds to nearest and uses pow(1./3, s)). The fold
check runs the cuts 32 and 28. The three penalty groups serve older-name counts 0..5, 6..12 and
13..29, so Q >= 12 is needed to reach the third; `fold` reports how many states each group wrote.

    python3 tools/Uniform2754IncompleteCrossCheck.py word path/to/pack_join_round_rank.cpp
    python3 tools/Uniform2754IncompleteCrossCheck.py fold path/to/up.cpp 12
    python3 tools/Uniform2754IncompleteCrossCheck.py end path/to/pack_join_incomp_end.cpp 5

Needs clang++ on PATH. Writes only to a temporary directory.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
from pathlib import Path
import random, struct, subprocess, sys, tempfile

N = 30
HALF = F(1, 2)

# ---- Uniform2754IncompleteWord

def live_mask(start, d, m):
    return sum(1 << j for j in range(4) if j < start or d < j or (j < d and (m >> j) & 1))

def live_len(start, d):
    return max(0, (d + 1 if d < 4 else 4) - start)

def live(p, start):
    law = {}
    for m in range(16):
        for d in range(5):
            if start <= d:
                key = (live_mask(start, d, m), d == 4)
                law[key] = law.get(key, 0) + p[m] * HALF ** live_len(start, d)
    return law

def send_mask(j, m):
    return 15 if (m >> j) & 1 else 15 ^ (1 << j)

def fresh(p, j):
    law = {}
    def add(key, v):
        law[key] = law.get(key, 0) + v
    add((15 ^ (1 << j), False), HALF)
    for m in range(16):
        add((send_mask(j, m), False), p[m] * HALF)
    for key, v in live(p, j + 1).items():
        add(key, v * HALF)
    return law

def push(law, avoid, ratio, src):
    dst = {}
    for (m, i), x in src.items():
        if m & avoid != avoid:
            continue
        for (h, s), w in law.items():
            if h & avoid != avoid:
                continue
            key = (m & h, i + int(s))
            dst[key] = dst.get(key, 0) + x * (w * ratio)
    return dst

def fresh_on(p, sel):
    law = {}
    for j in range(4):
        if sel(j):
            for key, v in fresh(p, j).items():
                law[key] = law.get(key, 0) + v
    return law

def tensor_pair(p, fee, avoid, k, n):
    dist = {(15, 0): fee}
    for _ in range(k):
        dist = push(live(p, 0), avoid, 1, dist)
    z = ({}, dist)
    after = lambda j: (2 * avoid >> j) & 1 == 1
    for t in range(n):
        r = F(1, t + 1)
        other = push(fresh_on(p, lambda j: True), avoid, r, z[0])
        for key, v in push(fresh_on(p, after), avoid, r, z[1]).items():
            other[key] = other.get(key, 0) + v
        z = (other, push(fresh_on(p, lambda j: not after(j)), avoid, r, z[1]))
    return z

def tensor(p, fee, good, M, k, n, i):
    z = tensor_pair(p, fee, M % 8, k, n)
    return (z[1] if good else z[0]).get((M, i), 0)

# ---- Uniform2754IncompleteBlockFold

def phi(c, d, l):
    return sum(comb(d, s) * comb(c, l - s) * F(1, 3) ** s for s in range(l + 1))

def kernel(B, T):
    """The value of every state under one block; T and the result are dicts on (k, a, u, c, d)."""
    cap, ret, merge, word = B['cap'], B['ret'], B['merge'], B['word']
    out = {}
    for gi, (lo, hi, mons) in enumerate(B['groups']):
        @lru_cache(maxsize=None)
        def contract(i, L, x, y, z):
            if lo <= y + z + L <= hi and i + x + y + z + L <= cap:
                return sum(T.get((i, x, y + j, c, z + L - j - c), 0)
                           * (factorial(L) * comb(y + j, j) * phi(c, z + L - j - c, L - j))
                           for j in range(L + 1) for c in range(z + L - j + 1))
            return 0
        @lru_cache(maxsize=None)
        def returns(a, l, i, x, y, z):
            gone = max(0, a - i)
            return sum(contract(i, l + r, x, y, z) * (comb(gone, r) * ret ** r)
                       for r in range(min(gone, max(0, hi - l)) + 1))
        for a in range(cap + 1):
            for good in (False, True):
                for m in range(16):
                    for (j, l, e, w) in mons[good][m][a]:
                        if not (j + a <= cap and l <= min(hi, cap - a)):
                            continue
                        for k in range(a + 1):
                            row = [(i, word.get((int(good), m, k, a - k, i), 0)) for i in range(a + 1)]
                            row = [(i, v) for i, v in row if v]
                            if not row:
                                continue
                            for x in range(cap + 1):
                                for y in range(cap + 1 - x):
                                    for z in range(cap + 1 - x - y):
                                        if x + y + z + j + a > cap:
                                            continue
                                        val = sum(v * returns(a, l, i, x, y, z) for i, v in row) * w
                                        if not val:
                                            continue
                                        s = (k, a - k + e, max(0, j - e) + x + (y if merge else 0),
                                             0 if merge else y, z)
                                        out[s] = out.get(s, 0) + val
                                        B['hits'][gi] += 1
    return out

# ---- Uniform2754IncompleteEndFold

def lin(base, p, n, h, r):
    return base * (comb(n, r) * p[0] ** (n - r) * p[1] ** r) if h == n and r <= n else 0

def pmul(x, y):
    z = {}
    for (h1, r1), v in x.items():
        for (h2, r2), w in y.items():
            z[h1 + h2, r1 + r2] = z.get((h1 + h2, r1 + r2), 0) + v * w
    return z

def repair(rho, price, cap, b, m):
    acc = {(0, 0): F(1)}
    for j in reversed([j for j in range(4) if (m >> j) & 1]):
        spot = {(h, r): lin(rho[h], price[b + j + 1 + (1 if h > 1 else 0)], h, h, r)
                for h in range(1, cap + 1) for r in range(h + 1)}
        acc = pmul(spot, acc)
    return acc

def fresh_law(p, pr, b, paid):
    law = {}
    if paid:
        for key, v in live(p, 0).items():
            law[key] = law.get(key, 0) + pr[0] * v
    for j in range(4):
        for key, v in fresh(p, j).items():
            law[key] = law.get(key, 0) + pr[b + j] * v
    return law

def end_dist(p, fee, L0, L1, k, n):
    dist = {(15, 0): fee}
    for _ in range(k):
        dist = push(live(p, 0), 0, 1, dist)
    cur = {(M, I, 0): v for (M, I), v in dist.items()}
    for t in range(n):
        ratio = F(1, t + 1); nxt = {}
        for R in range(t + 2):
            a = push(L0, 0, ratio, {(m, i): v for (m, i, rr), v in cur.items() if rr == R})
            if R > 0:
                for key, v in push(L1, 0, ratio, {(m, i): v for (m, i, rr), v in cur.items() if rr == R - 1}).items():
                    a[key] = a.get(key, 0) + v
            for (M, I), v in a.items():
                nxt[M, I, R] = v
        cur = nxt
    return cur

def word_kernel(B, Fv):
    """All states (k, h, r) within the capacity; Fv and the result are dicts."""
    cap = B['cap']; out = {}
    reps = [repair(B['rho'], B['price'], cap, B['b'], m) for m in range(16)]
    for k in range(cap + 1):
        for n in range(cap - k + 1):
            table = {}
            for fee, p in B['words']:
                L0 = fresh_law(p, [x[0] for x in B['price']], B['b'], B['paid'])
                L1 = fresh_law(p, [x[1] for x in B['price']], B['b'], B['paid'])
                for key, v in end_dist(p, fee, L0, L1, k, n).items():
                    table[key] = table.get(key, 0) + v
            for (m, i, r0), t in table.items():
                if not t or i > n + k:
                    continue
                for (h1, r1), c in reps[m].items():
                    for (fi, h2, r2), f in Fv.items():
                        if fi != i or not f:
                            continue
                        h = n + h1 + h2; r = r0 + r1 + r2
                        if h > cap or r > cap:
                            continue
                        if B['guard'] and h2 + k + n > cap:
                            continue
                        out[k, h, r] = out.get((k, h, r), 0) + t * c * f
    return out

def pay_kernel(cap, p, Fv):
    out = {}
    for (k, h2, r2), f in Fv.items():
        for r1 in range(k + 1):
            if k + h2 <= cap and r1 + r2 <= cap:
                key = (0, k + h2, r1 + r2)
                out[key] = out.get(key, 0) + lin(F(1, factorial(k)), p, k, k, r1) * f
    return out

def check_end(src, cap):
    rng = random.Random(3)
    def dy(lo=1, hi=8, den=8):
        return F(rng.randrange(lo, hi), den)
    words = []
    for _ in range(2):
        x = [rng.randrange(0, 5) for _ in range(16)]
        x[0] += 64 - sum(x)
        words.append((F(rng.randrange(1, 8), 8), [F(v, 64) for v in x]))
    bill = [[dy(0, 8) for _ in range(5)] for _ in range(cap + 1)]
    rho = [F(rng.randrange(0, 4)) for _ in range(cap + 1)]
    price = [(dy(), dy()) for _ in range(11)]
    text = str(len(words)) + '\n' + ' '.join(float(v).hex() for fee, p in words for v in (fee, *p)) + '\n'
    text += ' '.join(float(v).hex() for row in bill for v in row) + '\n'
    text += ' '.join(float(v).hex() for v in rho) + '\n'
    text += ' '.join(float(v).hex() for pair in price for v in pair) + '\n'
    code = Path(src).read_text()
    for old, new in [('constexpr int N=29;', f'constexpr int N={cap + 1};'), ('(b?28:0)', f'(b?{cap}:0)'),
                     ('min(4,28-k-n)', f'min(4,{cap}-k-n)'), ('n+k==28', f'n+k=={cap}'), ('k<28&&b', f'k<{cap}&&b')]:
        assert code.count(old) == 1, old
        code = code.replace(old, new)
    short = code.replace('kernel(0,n);kernel(4,n);', 'kernel(4,n);\n double v=1;\n'
                         ' for(int k=0;k<N;k++){if(k)v/=k;power(start[k],k,v,price[4]);}')
    assert short != code
    seed = {(k, h, r): bill[k][h] * lin(F(1), price[8], h, h, r)
            for k in range(cap + 1) for h in range(5) for r in range(h + 1)}
    second = dict(cap=cap, b=4, paid=False, guard=True, price=price, rho=rho, words=words)
    first = dict(cap=cap, b=0, paid=True, guard=False, price=price, rho=rho, words=words)
    finish = word_kernel(second, seed)
    exact = {'cut 36': word_kernel(first, finish), 'cut 40': pay_kernel(cap, price[4], finish)}
    for name, text_cpp in (('cut 36', code), ('cut 40', short)):
        with tempfile.TemporaryDirectory() as tmp:
            cpp = Path(tmp) / 'end.cpp'; cpp.write_text(text_cpp)
            raw = subprocess.run([build(cpp, tmp, ['-ffp-model=strict'])], input=text.encode(),
                                 capture_output=True, check=True).stdout
        n = cap + 1
        ref = struct.unpack('<%dd' % (n * n), raw)
        worst, count = 0., 0
        for h in range(n):
            for r in range(n):
                e = exact[name].get((0, h, r), 0); c = ref[h * n + r]
                assert F(c) >= e, (name, h, r, float(e), c)
                if e:
                    worst = max(worst, float(F(c) / e - 1)); count += 1
                else:
                    assert c == 0, (name, h, r, c)
        assert worst < 1e-12 and count
        print('end:', name, 'capacity', cap, 'nonzero coefficients', count,
              'C++ >= exact everywhere, max relative excess', worst)

# ---- the checks

def build(src, tmp, flags=()):
    exe = Path(tmp) / 'ref'
    subprocess.run(['clang++', '-O2', '-std=c++17', *flags, str(src), '-o', str(exe)], check=True)
    return exe

def check_word(src):
    rng = random.Random(1)
    words = []
    for _ in range(2):
        x = [rng.randrange(0, 5) for _ in range(16)]
        x[0] += 64 - sum(x)
        words.append((F(rng.randrange(1, 8), 8), [F(v, 64) for v in x]))
    text = str(len(words)) + '\n' + '\n'.join(
        ' '.join(float(v).hex() for v in (fee, *p)) for fee, p in words) + '\n'
    with tempfile.TemporaryDirectory() as tmp:
        raw = subprocess.run([build(src, tmp, ['-ffp-model=strict'])], input=text.encode(),
                             capture_output=True, check=True).stdout
    W = struct.unpack('<%dd' % (2 * 16 * N ** 3), raw)
    worst, count = 0., 0
    for t in (0, 1):
        for m in range(16):
            for k in range(4):
                for n in range(4):
                    for i in range(k + n + 1):
                        exact = sum(tensor(p, fee, bool(t), m, k, n, i) for fee, p in words)
                        ref = W[(((t * 16 + m) * N + k) * N + n) * N + i]
                        count += 1
                        assert F(ref) >= exact, (t, m, k, n, i)
                        if exact:
                            worst = max(worst, float(F(ref) / exact - 1))
                        else:
                            assert ref == 0
    assert worst < 1e-12
    print('word:', count, 'entries, C++ >= exact everywhere, max relative excess', worst)

def check_fold(src, q):
    H = q + 1
    rng = random.Random(7)
    def dy(lo=0, hi=16, den=16):
        return F(rng.randrange(lo, hi), den)
    seed = {(k, h): dy() for k in range(H + 1) for h in range(H + 1 - k)}
    def slots():
        S = [[[] for _ in range(H + 1)] for _ in range(4)]
        for i in range(4):
            for a in range(H + 1):
                mons = {(0, 0, 0): dy(1, 8, 8)}
                for _ in range(2):
                    j = rng.randrange(1, 3); l = rng.randrange(0, j + 1); e = rng.choice([0, j])
                    mons[(j, l, e)] = dy(1, 8, 8)
                S[i][a] = [(j, l, e, w) for (j, l, e), w in sorted(mons.items())]
        return S
    def masks(S):
        # The product over the failed slots of a mask, as `tables()` forms it.
        M = [[None] * (H + 1) for _ in range(16)]
        for a in range(H + 1):
            M[0][a] = [(0, 0, 0, F(1))]
            for m in range(1, 16):
                i = m.bit_length() - 1; tmp = {}
                for (pj, pl, pe, pw) in M[m ^ (1 << i)][a]:
                    for (j, l, e, w) in S[i][a + pj]:
                        if j + a + pj > H:
                            continue
                        key = (pj + j, pl + l, pe + e); tmp[key] = tmp.get(key, 0) + pw * w
                M[m][a] = [(j, l, e, w) for (j, l, e), w in sorted(tmp.items())
                           if j <= H - a and l <= j and e <= j and w]
        return M
    def pack_slots(S):
        out = b''
        for i in range(4):
            for a in range(H + 1):
                out += struct.pack('<i', len(S[i][a]))
                for (j, l, e, w) in S[i][a]:
                    out += struct.pack('<iii4xd', j, l, e, float(w))
        return out
    density = min(.3, 40 / H ** 2)
    def word():
        W = {}
        for t in (0, 1):
            for m in range(16):
                for k in range(H + 1):
                    for n in range(H + 1 - k):
                        for i in range(k + n + 1):
                            if rng.random() < density:
                                W[t, m, k, n, i] = dy(1, 8, 8)
        return W
    def pack_word(W):
        a = [0.] * (2 * 16 * N ** 3)
        for (t, m, k, n, i), v in W.items():
            a[(((t * 16 + m) * N + k) * N + n) * N + i] = float(v)
        return struct.pack('<%dd' % len(a), *a)
    z = [0.] * 900
    for (k, h), v in seed.items():
        z[k * 30 + h] = float(v)
    stream = struct.pack('<900d', *z)
    blocks = []
    for b in range(32, 3, -4):
        W = word() if b >= 28 else {}
        stream += pack_word(W)
        groups = []
        for lo, hi in ((0, 5), (6, 12), (13, 29)):
            S0 = slots(); S1 = slots()
            stream += pack_slots(S0) + pack_slots(S1)
            groups.append((lo, min(H, hi), {False: masks(S0), True: masks(S1)}))
        if b >= 28:
            blocks.append(dict(cap=H, ret=F(1, 256 if b == 32 else 512), merge=b == 32, word=W,
                               groups=groups, hits=[0, 0, 0]))
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([build(src, tmp), str(q), 'ref'], input=stream, check=True,
                       capture_output=True, cwd=tmp)
        ref = {}
        for b in (32, 28):
            raw = (Path(tmp) / f'ref{q}_{b}.bin').read_bytes(); ref[b] = {}
            for o in range(0, len(raw), 16):
                idx, w = struct.unpack('<qd', raw[o:o + 16]); key = []
                for _ in range(5):
                    idx, r = divmod(idx, N); key.append(r)
                ref[b][tuple(reversed(key))] = w
    T = {(k, 0, h, 0, 0): v for (k, h), v in seed.items()}
    for B, b in zip(blocks, (32, 28)):
        T = kernel(B, T)
        keys = {k for k, v in T.items() if v} | set(ref[b])
        worst = 0.
        for key in keys:
            exact = T.get(key, 0); c = ref[b].get(key, 0.)
            assert exact > 0 and c > 0, (b, key)
            worst = max(worst, abs(float(F(c) / exact) - 1))
        assert worst < 1e-9
        print('fold: load', q, 'cut', b, 'states', len(keys), 'writes per group', B['hits'],
              'max relative difference', worst)

if __name__ == '__main__':
    if len(sys.argv) >= 3 and sys.argv[1] == 'word':
        check_word(Path(sys.argv[2]))
    elif len(sys.argv) >= 4 and sys.argv[1] == 'fold':
        check_fold(Path(sys.argv[2]), int(sys.argv[3]))
    elif len(sys.argv) >= 4 and sys.argv[1] == 'end':
        check_end(Path(sys.argv[2]), int(sys.argv[3]))
    else:
        sys.exit(__doc__)
