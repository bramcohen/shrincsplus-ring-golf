"""Count and cross-check exact page identifications on g6r7's Late domain."""
from itertools import product


def tails(n, t):
    return sorted({min(n-t, 4*j) for j in range(n+1) if t > 5 or 4*j >= 10-t})


def shapes(n, b):
    if b == 1:
        for j in range(n+1):
            for k in range(min(10, j)+1):
                yield (1 if j >= 10 else 3, k, j-k, 0, 0)
        return
    h = min(n, 9)
    for j in range(min(n, 10)+1):
        for k in range(j+1):
            for z in tails(n, j):
                yield (1, k, j-k, 0, z)
            if j > 5:
                continue
            for y in range(h-j+1):
                if b == 2:
                    yield (3, k, j-k, y, 0)
                else:
                    for z in tails(n, j+y):
                        yield (2, k, j-k, y, z)
                    if y <= 5:
                        for z in range(h-j-y+1):
                            yield (3, k, j-k, y, z)


def eligible(age, k, x, y, z):
    return age == 3 and k <= 3 and x <= 5 and k+x+y+z <= 8


def erase(b, state):
    age, k, x, y, z, tx, ty, tz = state
    if k > 5 or k+x+y >= 10 or (x == 0 and (b <= 6 or not y or b == 10 or k+y >= 9)):
        tx = 0
    if not y and (b <= 7 or not z or not eligible(age, k, x, y, z)):
        ty = 0
    return age, k, x, y, z, tx, ty, tz


def invoice(b, state):
    age, k, x, y, z, tx, ty, tz = state
    if b < 8:
        return None
    if not eligible(age, k, x, y, z):
        return k, x+y+z
    return k, x, y, z, tx if x else 0, ty if y else 0, tz if z else 0, (ty+tz if y+z else 0)


def rates(state):
    age, k, x, y, z, _, ty, tz = state
    return k, x, y, z, age == 1, ty if y else 0, (2 if age == 2 else tz) if z else 0


def after(n, b, state, j):
    age, _, x, y, z, tx, ty, _ = state
    if j > 5 or j+x+y > 9:
        # Depth one resets all old tags. The outgoing flag and new tag
        # have no effect on equality, so use a single common new tag.
        r = x+(z if age == 1 else y)
        return 1, min(n-j, 4*((r+3)//4))
    if age == 1:
        a, rem, last = 2, min(n-j-x, 4*((z+3)//4)), 0
    else:
        a, rem = 3, min(y, n-x-j)
        last = ty if rem else 0
    return tuple(erase(b+1, (a, s, j-s, x, rem, 0, tx, last)) for s in range(j+1))


def count(n, pages, profiles=None):
    totals = [3*(n+1)]*3
    for b in range(1, 11):
        copies = 6 if b == 1 else 2
        pools = range(11 if b == 1 else 0, n+1)
        stage = set(shapes(n, b))
        initial = len(pools)
        erased = set()
        merged = {(k, n-k) for k in pools}
        for shape in stage:
            age, k, x, y, z = shape
            for tags in product((0, 2), (0, 2) if b != 1 and age != 1 else (0,),
                                (0, 2) if age == 3 and z else (0,)):
                initial += 1
                state = shape + tags
                rep = erase(b, state)
                erased.add(rep)
                if b == 10 and not eligible(*shape):
                    rep = (k, x+y+z)
                    assert invoice(b, state) == rep
                else:
                    if (age == 3 and (2, k, x, y, z) in stage and (not z or tags[2] == 2)
                            and (b <= 7 or not eligible(*shape))):
                        rep = (2, k, x, y, z, rep[5], rep[6], 0)
                    if state != rep:
                        assert invoice(b, state) == invoice(b, rep)
                        if b < 10:
                            assert rates(state) == rates(rep)
                            for j in range(k, min(10, n-x)+1):
                                assert after(n, b, state, j) == after(n, b, rep, j)
                merged.add(rep)
        if profiles is not None and b < 10:
            for key in merged:
                if len(key) > 2:
                    profiles[b][key[1], key[2]] += copies
        pages.append(copies*len(merged))
        for i, slots in enumerate((initial, len(erased)+len(pools), len(merged))):
            totals[i] += copies*slots
    return totals


def storage(pages, gap):
    # Stage zero is evaluated once per opening. Stage eleven is identically zero.
    best = [(0, ())]
    for b, size in enumerate(pages+[0], 1):
        best.append(min((cost+size, path+(b,)) for cost, path in best[-gap-1:]))
    cost, path = best[-1]
    return cost, path[:-1]


if __name__ == "__main__":
    layers = [[] for n in range(7, 29)]
    rows = [count(n, pages) for n, pages in enumerate(layers, 7)]
    print("28", rows[-1])
    print("all", list(map(sum, zip(*rows))))
    combined = list(map(sum, zip(*layers)))
    print("layers", combined)
    for gap in range(4):
        cost, path = storage(combined, gap)
        separate = sum(storage(page, gap)[0] for page in layers)
        print("gap", gap, path, cost, 5*((15*cost+31)//32), "separate", separate)
