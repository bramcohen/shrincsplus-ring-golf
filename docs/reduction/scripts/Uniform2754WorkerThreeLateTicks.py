"""Exact integer contractions of the late census tick lists."""

from functools import cache

import Uniform2754WorkerThreeLateTail as T


def pooled(j, group):
    v = 1 << (3 - j % 4)
    if group == 5:
        return (
            2048 - 2048 // v if j < 40 else 2048,
            8 - 8 // v if j < 36 else 0,
            2048 // v,
            0,
        )
    if group == 4:
        return (2048 if j < 40 else 2049, 1, 1, 1)
    return (2048 if j < 40 else 2052, 8 if j < 36 else 16, 4, 8)


def detailed(j, m, group, v):
    L = 3 - j % 4
    if group == 0:
        return (
            2048,
            max(2 * v, 1 << (3 - L)) if j < 36 else 16,
            0,
            2 * v if 7 + L <= m else 0,
        )
    if group == 1:
        return (
            2048,
            2 * v if j < 36 else 8 if j < 40 else 16,
            0,
            2 * v if 3 + L <= m else 0,
        )
    assert group == 2
    return (2048 if j < 40 else 2048 + v, 2 * v if j < 40 else 8, v, 2 * v)


def evaluator(j, degrees):
    """Fold a product of idle + fresh Z + joins Y + select X into levels.

    The degree in X is accumulated on the way down. Common list suffixes
    are shared. Y and Z count the two remaining arguments of level.
    """
    least, top = min(degrees), max(degrees)
    nodes = [None]

    @cache
    def cons(tick, suffix):
        height = nodes[suffix][-1] if suffix else 0
        nodes.append((*tick, suffix, height + int(tick[3] != 0)))
        return len(nodes) - 1

    @cache
    def walk(node, d, a, r):
        if not node:
            return T.level(j, d, a, r) if d in degrees else 0
        idle, fresh, join, select, nxt, can = nodes[node]
        if d + can < least or (j >= 40 and a + r > 4):
            return 0
        value = idle * walk(nxt, d, a, r)
        if fresh:
            value += fresh * walk(nxt, d, a, r + 1)
        if join:
            value += join * walk(nxt, d, a + 1, r)
        if select and d < top:
            value += select * walk(nxt, d + 1, a, r)
        return value

    def bill(groups):
        node = 0
        for tick, count in reversed(groups):
            for _ in range(count):
                node = cons(tick, node)
        return walk(node, 0, 0, 0)

    return bill, walk.cache_clear


def pool_table(j, n):
    run, clear = evaluator(j, T.degrees(j))
    center, live, cold = (pooled(j, i) for i in (5, 0, 4))
    values = {
        (s, r): run(((center, s), (live, r), (cold, n - s - r)))
        for s in range(n + 1)
        for r in range(n - s + 1)
    }
    clear()
    return values


def strip(group, count, hot):
    return ((group, 4, min(hot, count)), (group, 1, max(0, count - hot)))


def shape(n, x, y, z, tag, o, a, s):
    assert s <= a <= n - x and tag < 27
    second = min(y + z, n - x - a)
    return (
        *strip(0, a - s, o),
        *strip(1, x, int(tag % 3 != 0)),
        *strip(2, second, int(tag // 3 % 3 != 0) + int(tag // 9 != 0)),
        (4, 1, n - x - a - second),
        (5, 1, s),
    )


def fine_table(j, profiles):
    ans = dict.fromkeys(profiles, 0)
    L = 3 - j % 4
    for lo, hi in ((3, 2 + L), (3 + L, 6 + L), (7 + L, 28)):
        choices = tuple(d for d in T.degrees(j) if lo <= d <= hi)
        if not choices:
            continue
        run, clear = evaluator(j, choices)
        for key in ans:
            groups = tuple(
                (detailed(j, hi, g, v) if g < 4 else pooled(j, g), h)
                for g, v, h in key
                if h
            )
            ans[key] += run(groups)
        clear()
    return ans
