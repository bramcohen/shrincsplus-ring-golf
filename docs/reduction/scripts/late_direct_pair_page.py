"""Check 38-bit paired continuation slots in one shared state directory."""

from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_interleave import blocks, field, fit, normalize, rank, restore, word
from late_direct_six import evaluate, replay


def base(q):
    return (0, *q[1:])


def group(a, x):
    return x if a == 1 else 11+x


def directory(rows):
    seen = {}
    for n, pages in sorted(rows.items()):
        for (_, b, kind), table in pages.items():
            if not kind:
                for q in table:
                    key = normalize(b, base(q))
                    assert restore(n, word(key)) == base(q)
                    seen.setdefault(key, n)

    def order(key):
        family, (_, a, k, x, y, z, tag) = key
        return (family, group(a, x), seen[key], x, z if a == 1 else y,
                tag % 3 if a == 1 else tag % 9, k, a, z, tag)

    keys = [word(q) for q in sorted(seen, key=order)]
    index = {q: j for j, q in enumerate(keys)}
    size, m, a, b, offsets, out = fit(keys, 28)
    ranks = blocks([index[field(out, 28, j)] for j in range(size)], 14)
    return size, m, a, b, offsets, ranks, blocks(keys, 28)


def encode(idx, n, b, table):
    groups = defaultdict(dict)
    for q, value in table.items():
        i, a, k = q[:3]
        j = rank(idx, n, b, base(q))
        assert i in (0, 1) and 0 < value < 2**19 and a < 4 and k < 11
        g = group(a, q[3])
        assert g < 29
        groups[g][j] = groups[g].get(j, 0) + (value << (19*i))
    headers = [0]*29
    slots = []
    for g, data in sorted(groups.items()):
        start = min(data)
        length = max(data)+1-start
        assert max(start, length, len(slots)) < 4096
        headers[g] = start + (length << 12) + (len(slots) << 24)
        slots.extend(data.get(j, 0) for j in range(start, start+length))
    head = sum(v << (36*g) for g, v in enumerate(headers))
    body = blocks(slots, 38)
    decoded = {}
    for g in range(29):
        h = (head >> (36*g)) & (2**36-1)
        for t in range((h >> 12) & 4095):
            j = (h & 4095)+t
            v = field(body, 38, (h >> 24)+t)
            if not v:
                continue
            i, a, k, *rest = restore(n, field(idx[-1], 28, j))
            assert i == 0 and g == group(a, rest[0])
            for i in (0, 1):
                x = (v >> (19*i)) & (2**19-1)
                if x:
                    q = i, a, k, *rest
                    assert q not in decoded and rank(idx, n, b, base(q)) == j
                    decoded[q] = x
    assert decoded == table
    return head, body, len(slots)


def main(stored):
    idx = directory(stored)
    digits = 24+sum((x.bit_length()+3)//4 for data in idx[4:] for x in data)
    count = slots = 0
    for n, pages in stored.items():
        for (_, b, kind), rows in pages.items():
            if kind or not rows:
                continue
            h, data, length = encode(idx, n, b, rows)
            digits += (h.bit_length()+3)//4 + sum((x.bit_length()+3)//4 for x in data)
            count += len(rows)
            slots += length
    print("Keys", idx[0], "fine entries", count, "slots", slots, "hex digits", digits)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(evaluate(replay.R.generate(verify=True))[1])
