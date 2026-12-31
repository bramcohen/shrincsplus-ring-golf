"""Compare Front search trees by exact dynamic counts and replay profiles."""
import sys
from pathlib import Path
from functools import cache
from hashlib import sha256
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as S


def remaining(l):
    return S.WIDTH - (S.ARCS[l][1] if l >= 0 else 0)


@cache
def floor(d, l, z):
    v = remaining(l)
    if d:
        for j, _, flag, r in S.choices(l, -1, z):
            v = min(v, r+floor(d-1, j, flag))
    return v


@cache
def visits(mode, d, l, p, z, g):
    live = int(g + remaining(l) <= S.MAXG)
    size = 1
    if d:
        for j, h, flag, r in S.choices(l, p, z):
            v = (0 if mode == 0 else floor(d-1, j, flag) if mode == 1
                 else S.best(j, h, flag, d-1))
            if g+r+v <= S.MAXG:
                a, b = visits(mode, d-1, j, h, flag, g+r)
                size += a
                live += b
    return size, live


def paths(d, l, p, z, g, path):
    if g + remaining(l) <= S.MAXG:
        yield path, g+remaining(l)
    if d:
        for j, h, flag, r in S.choices(l, p, z):
            if g+r+floor(d-1, j, flag) <= S.MAXG:
                yield from paths(d-1, j, h, flag, g+r, path+(j,))


if __name__ == '__main__':
    root = S.MAXM, -1, -1, False, 0
    for mode in range(3):
        print('visits', mode, *visits(mode, *root))
    print('states', floor.cache_info().currsize, S.best.cache_info().currsize)
    digest = sha256()
    count = skipped = records = 0
    for row, ref in zip(paths(*root, ()), S.short_sets(), strict=True):
        assert row == ref
        p, gap = row
        count += 1
        if len(p) == 3 and not gap:
            skipped += 1
            continue
        a, z, first, iv = S.classify(p)
        image = S.images(iv)
        assert sum(u-l for l, u in iv) == gap
        records += sum(1 for _ in S.delete(p))
        data = (len(p), *p, gap, (a < 0)+(z < 0), *image, first*7+z+1, S.fee(a, z))
        digest.update((' '.join(map(str, data))+'\n').encode())
    print('paths', count, 'skipped', skipped, 'entries', records)
    print('profiles', digest.hexdigest())
