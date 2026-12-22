"""Group a sparse price page by shared successor choices.

The resulting positions, keys and weights are proposals. Lean checks the
key of every hit, and requires every nonzero rate to have a price.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import groupby
from typing import NamedTuple


def pack(values, bits):
    items = list(values)
    if any(x < 0 or x.bit_length() > bits for x in items):
        raise ValueError(f"field exceeds {bits} bits")
    if bits % 8 == 0:
        return int.from_bytes(b"".join(x.to_bytes(bits // 8, "little") for x in items), "little")
    return sum(x << (bits * j) for j, x in enumerate(items))


class Key(NamedTuple):
    age: int
    flag: int
    k: int
    x: int
    y: int
    z: int
    tag: int

    def code(self):
        return (self.age << 27 | self.flag << 25 | self.k << 20 |
                self.x << 15 | self.y << 10 | self.z << 5 | self.tag)

    @classmethod
    def parse(cls, word):
        r = cls(word >> 27, word >> 25 & 1, *(word >> b & 31 for b in (20, 15, 10, 5, 0)))
        if r.code() != word or r.age not in (1, 2, 3) or r.tag >= 27:
            raise ValueError(f"bad row key {word}")
        return r

    def head(self):
        if self.age == 1:
            return self
        return self._replace(age=2, z=0, tag=self.tag % 9)

    def weight(self, n):
        cold = n - self.k - self.x - self.y - self.z
        if cold < 0:
            raise ValueError("overfilled row")
        y = self.y if self.age > 1 else min(1, self.z)
        z = self.z if self.age > 1 else max(self.z - 1, 0)
        hot_y = int(y > 0 and (self.age == 1 or self.tag // 3 % 3 == 2))
        hot_z = int(z > 0 and (self.age < 3 or self.tag // 9 == 2))
        code = cold + 32 * (z - hot_z) + 1024 * hot_z + 2048 * (y - hot_y) + 65536 * hot_y
        return code, hot_y + z + cold, y + z + cold

    def seed(self, n, j, first):
        if (not first and j > 5) or j + self.x + self.y > 9:
            old = self.z if self.age == 1 else self.y
            return Seed(j, 1, 0, min(n - j, 4 * ((self.x + old + 3) // 4)), 0)
        if self.age == 1:
            return Seed(j, 2, self.x, min(n - j - self.x, 4 * ((self.z + 3) // 4)), self.tag % 3)
        rem = min(self.y, n - self.x - j)
        return Seed(j, 3, self.x, rem, self.tag % (9 if rem else 3))


class Seed(NamedTuple):
    j: int
    age: int
    y: int
    z: int
    tag: int

    def key(self, q):
        band, s = divmod(q, self.j + 1)
        return Key(self.age, band // 2, s, self.j - s, self.y, self.z, 2 * (band % 2) + 3 * self.tag)


@dataclass
class Batch:
    head: Key
    top: int
    seeds: tuple
    keys: list


class Layout:
    def __init__(self, n, keys, first=False):
        self.n = n
        self.first = first
        self.batches = []
        self.ids = {}
        self.keys = []
        self.offsets = [0]
        self.classes = []
        table = defaultdict(set)
        def signature(r):
            return r.flag, r.k, r.head()
        for (_, k, head), entries in groupby(sorted(keys, key=signature), signature):
            top = 0 if first else min(10 - k, n - k - head.x)
            if top < 0:
                raise ValueError("unexpected fine count")
            choices = tuple(head.seed(n, k + d, first) for d in range(top + 1))
            for d, seed in enumerate(choices):
                table[head.flag, k, d].add(seed)
            rows = sorted(entries)
            for base in range(0, len(rows), 32):
                chunk = rows[base:base + 32]
                self.batches.append(Batch(head, top, choices, chunk))
                for r in chunk:
                    self.ids[r] = len(self.keys) + 1
                    self.keys.append(r)
                self.offsets.append(len(self.keys))
        if len(self.keys) != len(self.ids):
            raise ValueError("duplicate row")
        for pair, group in groupby(enumerate(self.batches), lambda x: (x[1].head.flag, x[1].head.k)):
            seq = list(group)
            self.classes.append((*pair, seq[0][0], len(seq)))
        self.seeds = sorted(set().union(*table.values()))
        self.choices = {k: sorted(v) for k, v in table.items()}

    def sites(self, next_page):
        slots = []
        starts = []
        for g in self.seeds:
            starts.append(len(slots))
            for q in range(4 * (g.j + 1)):
                row = g.key(q)
                if row.k > 10:
                    slots.append(len(next_page.keys) + 1 + 32 * row.flag + row.k)
                else:
                    slots.append(next_page.ids.get(row, 0))
        return starts, slots

    def locations(self):
        return {key.code(): 256 * g + j for g, batch in enumerate(self.batches)
                for j, key in enumerate(batch.keys)}
