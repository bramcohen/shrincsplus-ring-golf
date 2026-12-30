"""Count distinct supported guard arguments per reduction interval."""


def states(n):
    for k in range(n + 1):
        for x in range(n + 1 - k):
            for y in range(n + 1 - k - x):
                for h in range(n + 1 - k - x - y):
                    for w in range(n + 1 - k - x - y - h):
                        yield k, x, y, h, w


def reorder(n, s):
    k, h, w, slack, x = s
    return k, x, n - sum(s), h, w


def cost(order, width):
    return sum(len({(k, x+y, h, w) for k, x, y, h, w in order[i:i+width] if k <= 8})
               for i in range(0, len(order), width))


if __name__ == '__main__':
    ranks = list(states(9))
    grouped = [reorder(9, s) for s in ranks]
    assert sorted(grouped) == ranks
    for width in (32, 64, 128, 256, 512, 1024, 2002):
        print(width, cost(ranks, width), cost(grouped, width))
