"""Finite layout of a load and a block. All row prices are strictly positive."""
from pathlib import Path
from layout import Key, Layout, pack


class Page:
    def __init__(self, n, block, path):
        self.n = n
        self.block = block
        self.fine = {}
        self.pool = {}
        with Path(path).open(encoding="ascii") as stream:
            for line in stream:
                kind, ident, price = line.split()
                if kind == "D":
                    continue
                if kind == "P":
                    target, key = self.pool, int(ident)
                elif kind == "F":
                    target, key = self.fine, Key.parse(int(ident))
                else:
                    raise ValueError("unexpected price record")
                if key in target or not 0 < int(price) <= 2**288:
                    raise ValueError(f"invalid price record {line}")
                target[key] = int(price)
        if block and set(self.pool) != {32*i+k for i in range(2) for k in range(n+1)}:
            raise ValueError("missing pool entry")
        self.layout = Layout(n, self.fine, block == 0)
        if not block and set(self.fine) != {Key(3, 0, k, 0, 0, 0, 0) for k in range(n+1)}:
            raise ValueError("unexpected initial rows")

    def amounts(self):
        return [self.fine[k] for k in self.layout.keys] + [self.pool.get(k, 1) for k in range(64)]

    def data(self):
        return pack((v - 1 for v in self.amounts()), 288)

    def words(self, previous):
        starts, sites = previous.sites(self.layout)
        values = [0] + self.amounts()
        return pack((values[s] for s in sites), 640 if previous.first else 512)


def column(layout, i, k, d):
    return layout.choices.get((i, k, d), ())


def ids(layout):
    seeds = {g: j for j, g in enumerate(layout.seeds)}
    offsets, data = [], []
    for i in range(2):
        for k in range(layout.n+1):
            for d in range(11):
                offsets.append(len(data))
                data.extend(seeds[s] for s in column(layout, i, k, d))
    offsets.append(len(data))
    return pack(offsets, 24), pack(data, 16)


def jobs(layout):
    for x in layout.batches:
        choices = [column(layout, x.head.flag, x.head.k, d).index(seed)
                   for d, seed in enumerate(x.seeds)]
        codes, early, late = zip(*(r.weight(layout.n) for r in x.keys))
        if max(choices) >= 1024 or x.top > 10:
            raise ValueError("job exceeds capacity")
        yield (x.head.code() | x.top << 32 | max(early) << 36 | max(late) << 41 |
               pack(choices, 10) << 46 | pack(codes, 17) << 156)
