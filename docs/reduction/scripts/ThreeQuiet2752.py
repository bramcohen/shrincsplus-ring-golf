"""Replay a Project.Holds prefix with a second-word Used far helper."""
from pathlib import Path
import re


def word(name, index):
    source = (Path(__file__).resolve().parents[3] / "src/Alias29Alphabet.lean").read_text()
    packed = int(re.search(rf"^def {name} : Nat := (0x[\da-fA-F]+)", source, re.M)[1], 16)
    assert 0 <= index < (1445 if name == "middle" else 255 if name in ("top", "second") else 2025)
    return tuple((packed >> (16 * index + 4 * d)) & 15 for d in range(4))


def child(x, bit):
    return (2 * x + bit) % 2049


def main():
    j = 8
    t = j + 1
    s = t + (3 - j % 4)
    target, helper = word("middle", 235), word("middle", 0)
    others = [word(name, 0) for name in ["top", "second"] + ["middle"] * 6 + ["last"] * 3]
    assert target == (1, 0, 3, 8) and helper == (0, 0, 4, 8)
    # Target, ordinary helper, far, middle, near, carrier.
    # Each code packs the owner above nine chronological bits, earliest high.
    codes = [0, 0, 514, 513, 513, 0]
    turns = [[(v >> (t - 1 - d)) & 1 for d in range(t)] + [0] * (46 - t)
             for v in codes]
    turns[2][10] = turns[2][18] = 1
    turns[3][9] = turns[4][10] = turns[5][9] = 1
    sites = []
    for v, bits in zip(codes, turns):
        path = [v >> t]
        assert path[0] < 16
        for bit in bits:
            path.append(child(path[-1], bit))
        sites.append(path)

    def rank(i, d):
        # Use rank index zero on the other words, equal for all labels.
        if 8 <= d < 12:
            return (target if i == 0 else helper)[d - 8]
        return others[d // 4][d % 4]

    def service(i, d):
        x, bit = sites[i][d], turns[i][d]
        return (child(x, bit) == 1 or
                (child(x, 1 - bit) == 1 and rank(0, d) <= rank(i, d)))

    originals = range(1, 5)
    assert all(service(1, d) for d in range(j))
    assert not any(service(i, j) for i in originals)
    children = {child(sites[i][t], b) for i in originals for b in range(2)}
    assert not {2, 3} <= children
    # Reversed first frame at sibling 1, generation one.
    for i, offset in [(2, 0), (3, 1), (4, 2)]:
        assert sites[i][t + 1] == (2 + 1 - (1024 + offset)) % 2049
    assert turns[4][t + 1] == 1
    assert sites[5][0] == 0 and turns[5][:t + 1] == [0] * t + [1]
    assert all(service(1, d) for d in range(t, 44))
    assert sites[1][44:] == sites[0][44:]  # take identical guard ranks
    d = 18
    assert s + 4 <= d < s + 8
    assert sites[2][d] == 1024 and sites[2][d + 1] == child(sites[0][d], 0) == 0
    print("miss", j, "cut", s, "second word", s + 4, "through", s + 7)
    print("far Used", d, "sites", sites[2][d:d + 2])


if __name__ == "__main__":
    main()
