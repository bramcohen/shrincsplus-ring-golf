"""Compare all relevant site masks with scalar rows, including the timing inputs."""

from ast import literal_eval
from pathlib import Path
from random import Random

SRC = Path(__file__).resolve().parents[3] / "src"
B = 1 << 48
H = B // 2
U = (1 << 32) - 1
ZERO = (0,) * 10


def read_table(name):
    suffix = "G" if name == "JG" else ""
    lines = (SRC / f"Uniform2752InteriorBandTransportCheck{suffix}.lean").read_text().splitlines()
    return literal_eval(next(r for r in lines if r.startswith(f"def {name} ")).split(":= ")[1])


N, G, L = map(read_table, ("JN", "JG", "LN"))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def scalar(v, s, b, f, guard):
    def row(n):
        t = s - n
        if not 0 <= t < 36:
            return ZERO
        d = b - t // 4
        if 1 <= d <= 3 and f // 2**(d - 1) % 2 == 0:
            return ZERO
        return v[t]

    early = row(10)[0] + 3 * row(10)[1] + row(11)[1]
    if guard:
        early += 3 * row(9)[0] + 7 * row(9)[1]
    vector = [x for n in range(9 if guard else 10, 14) for x in row(n)[2:]]
    short = max(dot(r, vector) for r in (G if guard else N))
    late = sum(max(dot(r, row(k)[2:]) for r in rows) for k, rows in enumerate(L, 14))
    return early + short + late


def pack(xs):
    return sum(x * B**i for i, x in enumerate(xs))


def reduce_word(word, n, stride):
    while n > 1:
        n = (n + 1) // 2
        width = stride * n
        upper, lower = divmod(word, B**width)
        guards = pack([H] * width)
        t = (guards + lower - upper) & guards
        word = upper ^ ((upper ^ lower) & (t - (t >> 47)))
    return word


def check_group(v):
    cache = {}
    for t, x in enumerate(v):
        lanes = [[dot(row, x[2:]) for row in rows] for rows in L]
        w = pack(lane[i] if i < len(lane) else 0 for i in range(8) for lane in lanes)
        reduced = reduce_word(w, 8, 6)
        assert reduced == pack(map(max, lanes))
        cache[t] = reduced

    def get(t):
        return v[t] if 0 <= t < 36 else ZERO

    words = [0] * 10
    tags = [pack((m >> i) & 1 for m in range(16)) for i in range(4)]
    for s in range(10, 46):
        a = (s - 10) // 4
        scores = [0, 0]
        for i in range(4):
            t = s - 10 - i
            if t >= 0:
                scores[a - t // 4] += pack(dot(r[8*i:8*i+8], get(t)[2:]) for r in N)
        x, y = scores
        short = [reduce_word(z, 48, 1) for z in (0, x, y, x+y)]
        w = pack(short[m % 4] for m in range(16))
        w += tags[0] * (get(s-10)[0] + 3 * get(s-10)[1])
        if s >= 11:
            w += tags[a - (s-11)//4] * get(s-11)[1]
        for k in range(6):
            t = s - 14 - k
            if t >= 0:
                w += tags[a - t//4] * (cache[t] // B**k % B)
        words.append(w)

    ordinary = 0
    for t in range(44):
        for s in range(t, min(t+10, 46)):
            a = max(0, s-10) // 4
            b = t // 4
            assert b >= a
            for f in range(8):
                m = 15 - ((2*(7-f)) >> (b-a))
                y = words[s] // B**m % B
                assert y == scalar(v, s, b, f, False)
                ordinary += y
    guards = 0
    for f in (3, 7):
        scores = [sum(dot(r[8*i:8*i+8], get(35-i)[2:]) for i in range(5)
                      if (35-i)//4 < 8 or f == 7) for r in G]
        assert reduce_word(pack(scores), 130, 1) == max(scores)
        guards += scalar(v, 44, 11, f, True)
    return ordinary, guards


if __name__ == "__main__":
    assert [len(t) for t in [N, G, *L]] == [48, 130, 7, 6, 5, 4, 3, 2]
    assert all(min(r) >= 0 for t in [N, G, *L] for r in t)
    assert [max(map(sum, t)) for t in [N, G]] == [4040, 4040]
    assert max(sum(r) for rows in L for r in rows) == 360
    assert (4040 + 6*360 + 15)*U < H
    for n, stride in [(48, 1), (130, 1), (8, 6)]:
        for i in range(n * stride):
            assert reduce_word((H-1)*B**i, n, stride) == (H-1)*B**(i % stride)
    rng = Random(2752)
    bands = [[ZERO]*36, [(U,)*10]*36,
             [tuple(U if (i+j)%3 else 0 for i in range(10)) for j in range(36)],
             [tuple(rng.randrange(2**32) for _ in range(10)) for _ in range(36)]]
    for band in bands:
        print(check_group(band))
