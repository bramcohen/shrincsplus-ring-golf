"""Deterministic displacement index. A miss remains subject to the Lean key check."""
from layout import pack

PRIME = 4294967291


def index(labels):
    n = len(labels)
    buckets = max(4, (n + 2) // 3)
    size = (5 * n + 3) // 4
    for attempt in range(300):
        a = 2654435761 + 104729 * attempt
        b = 2246822519 + 90863 * attempt
        work = [[] for _ in range(buckets)]
        for key, addr in labels.items():
            work[key * a % PRIME % buckets].append((key * b % PRIME % size, addr))
        if any(len({x for x, _ in row}) != len(row) for row in work):
            continue
        delta = [0] * buckets
        table = [None] * size
        for j in sorted(range(buckets), key=lambda j: -len(work[j])):
            if not work[j]:
                break
            for offset in range(size):
                if all(table[(x + offset) % size] is None for x, _ in work[j]):
                    delta[j] = offset
                    for x, addr in work[j]:
                        table[(x + offset) % size] = addr
                    break
            else:
                break
        if all(table[(k * b % PRIME + delta[k * a % PRIME % buckets]) % size] == v
               for k, v in labels.items()):
            return a, b, buckets, size, pack(delta, 16), pack((x or 0 for x in table), 24)
    raise ValueError("could not assign disjoint lookup positions")
