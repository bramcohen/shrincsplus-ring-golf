"""Small exhaustive checks for ReaderLogAssembly2752, independent of Lean."""

from itertools import product

# Two tip starts and two key starts test many-to-one forward links.
SAVED = {"a", "b", "x", "y", "m"}
QUERIES = "abtxymk"
NEXT = {"a": "t", "b": "t", "x": "m", "y": "m", "m": "k"}


def check(walk):
    first = {}
    spent = set()
    ticks = 0
    largest = 0
    for i, q in enumerate(walk):
        chain = []
        cost = 1
        if q not in first:
            if q in SAVED:
                cost = 0
            elif q == "t":
                for p in "ab":
                    if p in first:
                        chain = [p]
                        break
            elif q == "k" and "m" in first:
                for p in "xy":
                    if p in first and first[p] < first["m"]:
                        chain = [p, "m"]
                        break
            cost += len(chain)
            first[q] = i

        # Independently enumerate the chronologically ordered paths.
        paths = []
        if first[q] == i and q in "tk":
            for p in first:
                if p in "ab" and NEXT[p] == q:
                    paths.append([p])
                if p in "xy" and "m" in first and q == "k" and first[p] < first["m"]:
                    paths.append([p, "m"])
        assert bool(chain) == bool(paths)
        if chain:
            assert chain in paths
        for p, v in zip(chain, chain[1:] + [q]):
            assert NEXT[p] == v and first[p] < first[v]
            assert first[p] not in spent
            spent.add(first[p])
        ticks += cost
        assert ticks <= i + 1
        largest = max(largest, cost)
    return ticks, largest


def main():
    # The relay was read before its predecessor. Repeating it cannot repair the order.
    assert check("mxmk") == (2, 1)
    assert check("xmkk") == (4, 3)
    assert check("atxmk") == (5, 3)
    assert check("abtxymk") == (5, 3)
    counts = [0] * 4
    for walk in product(QUERIES, repeat=6):
        _, largest = check(walk)
        counts[largest] += 1
    assert sum(counts) == 7**6 and counts[2] and counts[3]
    print("walks", sum(counts), "by largest tick cost", counts)


if __name__ == "__main__":
    main()
