"""Check the packed reader degree choice over the Walk tariff degree box."""


def run():
    seen = set()
    reads = ranks = 0
    for q in range(6,29):
        for n in range(q+1):
            big = n > 12
            d = max(n,q if big else min(12,q))
            assert n <= d <= 28
            seen.add((q,d))
            reads += n+1 + 2*(n+1)**2
        for s in range(q+1):
            for p in range(q-s+1):
                for y in range(p+1):
                    assert s+(p-y)+y == s+p <= 28
                    ranks += 1
    print(len(seen), "load/degree layouts,", reads, "component index tuples,", ranks, "rank triples")


if __name__ == "__main__":
    run()
