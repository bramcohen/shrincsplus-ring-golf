"""Count exact Ordered menu fibers before tariff evaluation."""
from itertools import product


def run(j):
    releases = []
    for t, r, marked in product(range(j+1), (1, 2, 4), (False, True)):
        if r == 4 and not marked and t % 4 == 0:
            continue
        for d in range(1, r+1):
            releases.append((t, d, r if marked else 1, 1 if marked else r))
    counts = []
    for mode in range(3):
        costs = {}
        for t, d, premium, credit in releases:
            age = min(4, j//4 - t//4)
            group = (4, 1) if age == 4 else (
                (0, 1) if mode == 2 else (min(age, 2) if mode == 1 else age, premium))
            key = (t, d, group)
            costs[key] = min(credit, costs.get(key, credit))
        for t, d, premium, credit in releases:
            age = min(4, j//4 - t//4)
            tag = (4, 1) if age == 4 else (
                (0, 1) if mode == 2 else (min(age, 2) if mode == 1 else age, premium))
            expected = 1 if age == 4 or mode == 2 or premium != 1 or d == 1 else (2 if d == 2 else 4)
            assert costs[t, d, tag] == expected
        counts.append(len(costs)+2)
    assert counts[0] == counts[1] and counts[2] == 4*(j+1)+2
    return (len(releases)+2, *counts)


if __name__ == '__main__':
    for j in range(44):
        print(j, *run(j))
