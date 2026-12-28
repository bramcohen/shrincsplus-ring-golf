"""Complete the pooled price triangle and retain only visited detailed invoices."""

from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import late_direct_pair_page as panels
import late_direct_six as six
from late_direct_interleave import blocks, field, rank, restore


def evaluate(deck):
    original = six.invoices.store

    def store(n, dates, data, record):
        fine, pool = original(n, dates, data, record)
        for k in range(n+1):
            for r in range(n-k+1):
                for i in range(2):
                    pool(i, k, r)
        return fine, pool

    with patch.object(six.invoices, "store", store):
        return six.evaluate(deck)


def order(idx, bills):
    seen = {}
    for (n, b, kind), rows in sorted(bills.items()):
        if not kind:
            for _, k, x, y, z, t in rows:
                j = rank(idx, n, b, (0, 3, k, x, y, z, t))
                seen.setdefault(j, n)
    reverse = sorted(seen, key=lambda j: (seen[j], j))
    forward = [len(reverse)] * idx[0]
    for p, j in enumerate(reverse):
        forward[j] = p
    assert len(forward) < 4096
    return blocks(forward, 12), blocks(reverse, 12)


def encode(idx, mapping, bills, n, b):
    forward, reverse = mapping
    other = bills[n, b, 1]
    fine = bills[n, b, 0]
    pool = blocks([other[i, k, d-k] for d in range(n+1) for k in range(d+1)
                   for i in range(2)], 19)
    positions = {}
    for (i, k, x, y, z, t), value in fine.items():
        j = rank(idx, n, b, (0, 3, k, x, y, z, t))
        p = field(forward, 12, j)
        assert 2*p+i not in positions and 0 <= value+1 < 2**19
        positions[2*p+i] = value+1
    size = max(positions)//2+1
    body = blocks([positions.get(key, 0) for key in range(2*size)], 19)
    decoded = {}
    for p in range(size):
        j = field(reverse, 12, p)
        assert field(forward, 12, j) == p
        flag, a, k, x, y, z, t = restore(n, field(idx[-1], 28, j))
        assert flag == 0 and a == 3
        for i in range(2):
            v = field(body, 19, 2*p+i)
            if v:
                decoded[i, k, x, y, z, t] = v-1
    assert decoded == fine
    assert len(other) == (n+1)*(n+2)
    for (i, k, r), v in other.items():
        d = k+r
        assert field(pool, 19, d*(d+1)+2*k+i) == v
    return size, body, pool


def check(stored, bills):
    idx = panels.directory(stored)
    mapping = order(idx, bills)
    entries = pooled = allocated = 0
    arrays = list(mapping)
    for n in range(7, 29):
        for b in range(8, 11):
            size, body, pool = encode(idx, mapping, bills, n, b)
            arrays.extend((body, pool))
            entries += len(bills[n, b, 0])
            pooled += len(bills[n, b, 1])
            allocated += 2*size
    digits = sum(max(1, (v.bit_length()+3)//4) for table in arrays for v in table)
    print("Fine", entries, "allocated", allocated, "pooled", pooled, "hex digits", digits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    _, stored, bills = evaluate(six.replay.R.generate(verify=True))
    check(stored, bills)
