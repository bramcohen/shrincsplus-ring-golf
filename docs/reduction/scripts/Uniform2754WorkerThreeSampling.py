"""Exact finite check of the joint draw in Sampling, using toy alphabets only."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product


BIT = range(2)
WORD = range(4)
PACKETS = ((0, 1), (2,))  # fibres of the two layouts
TABLES = tuple(product(range(8), BIT))  # second coordinate pads the raw domain
LEAF = (0, 0, 1, 2, 2, 2, 2, 2)  # 2 exceeds the common leaf cap
FRAMES = tuple(product(WORD, repeat=2))


def mask(upper, packet, table):
    local, pad = table
    return (local // 4 ^ (packet & 1), pad ^ (upper & 1))


def tier(upper, table):
    if upper == 2 or LEAF[table[0]] == 2:
        return None
    return upper  # 0 strong, 1 weak


def decode(upper, label, z):
    return None if (z + label + upper) % 4 == 0 else upper


def score(y, coin):
    upper, local, packet, salt, frames = y
    if upper == 1 and packet == 1 and local == 2:
        return False
    r = salt % 2
    word = frames[r]
    repeated = frames[salt & 1]
    return word < 2 and (repeated + local + packet + salt // 2 + coin) % 2 == 0


def source():
    # Weight a packet from the singleton fibre twice as much as either
    # packet from the pair. Keep the two overwritten original bits.
    counts, wins, mass = Counter(), Counter(), Counter()
    for upper, local, old_packet, old_salt, frames in product(
        range(3), range(8), BIT, BIT, FRAMES
    ):
        raw = [upper, local, old_packet, old_salt, frames]
        for salt, fibre, coin in product(WORD, PACKETS, BIT):
            for packet in fibre:
                weight = 2 // len(fibre)
                y = raw.copy()
                y[3] = salt
                y[2] = packet
                for pad, d in product(BIT, BIT):
                    table = (local, pad)
                    k = mask(upper, packet, table)
                    j = (upper, packet, k)
                    t = tier(upper, table)
                    mass["total"] += weight
                    mass["weak"] += weight * (t == 1)
                    x = t is not None and score(y, coin)
                    mass["L"] += weight * x
                    # The group with local < 4 has labels 0,0,1 and
                    # one unusable table. The other group has none usable.
                    if upper == 2 or k[0] != packet % 2:
                        continue
                    h = tuple(decode(upper, 0, z) for z in frames)
                    key = (j, table, salt % 2, h, d)
                    counts[key] += weight
                    wins[key] += weight * x
                    mass["discordant"] += weight * (t is not None and LEAF[local] != 0)
    total = mass["total"]
    return tuple({k: F(v, total) for k, v in a.items()} for a in (counts, wins, mass))


def sampled():
    counts, wins, mass = {}, {}, Counter()
    for upper, fibre in product(range(3), PACKETS):
        prior = F(1, 3 * len(PACKETS) * len(fibre))
        for packet in fibre:
            chunks = defaultdict(list)
            for table in TABLES:
                chunks[mask(upper, packet, table)].append(table)
            for k, chunk in chunks.items():
                usable = [t for t in chunk if tier(upper, t) is not None]
                if not usable:
                    continue
                labels = Counter(LEAF[t[0]] for t in usable)
                label = max(labels, key=labels.get)
                assert label == 0 and {tier(upper, t) for t in usable} == {upper}
                assert len(usable) < len(chunk)  # filtering here changes the law
                missed = min(sum(LEAF[t[0]] != a for t in usable) for a in labels)
                assert missed == len(usable) - labels[label]
                j = (upper, packet, k)
                weight = prior * F(len(chunk), len(TABLES))
                mass["retained"] += weight
                mass["weak"] += weight * (upper == 1)
                mass["discordant"] += weight * F(missed, len(chunk))
                lifts = defaultdict(list)
                for z in WORD:
                    lifts[decode(upper, label, z)].append(z)
                for t, r, h0, h1, d in product(chunk, BIT, lifts, lifts, BIT):
                    h = (h0, h1)
                    key = (j, t, r, h, d)
                    eta = F(len(lifts[h0]) * len(lifts[h1]), len(WORD) ** 2)
                    counts[key] = weight / len(chunk) / 2 * eta / 2
                    # Lift the sampled start and both decoded frame words,
                    # then average the remaining independent trial coin.
                    scores = [
                        t in usable and score((upper, t[0], packet, r + 2 * high, z), coin)
                        for high, coin, *z in product(BIT, BIT, lifts[h0], lifts[h1])
                    ]
                    wins[key] = counts[key] * F(sum(scores), len(scores))
    return counts, wins, mass


def headers():
    for q in range(65536):
        local = q % 256 == 231 or q == 0x0500
        frame = q == 3
        assert sum((local, frame, q == 2, q % 4096 == 1)) <= 1
        if q % 4096 in (0, 256, 2304, 1):
            assert not local and not frame
        for level in range(4):
            main = q in (0x0500, 0x0600) if level == 0 else q == 512 + 4096 * (level - 1)
            if main or q % 4096 == 4 + 256 * level:
                assert not frame and (level == 0 or not local)


def first_none(law, start):
    rows = [(h[0], p) for (j, t, r, h, _), p in law.items()
            if j[0] == 0 and t == (0, 0) and r == start]
    return sum(p for a, p in rows if a is None) / sum(p for _, p in rows)


def main():
    headers()
    before, actual, original = source()
    after, lifted, mixture = sampled()
    assert before == after and actual == lifted
    assert sum(after.values()) == mixture["retained"] == F(1, 3)
    assert original["weak"] == F(1, 8) and mixture["weak"] == F(1, 6)
    assert original["discordant"] == mixture["discordant"] == F(1, 12)
    assert original["L"] == sum(lifted.values()) > 0
    assert [first_none(before, r) for r in BIT] == [F(1, 4), F(1, 4)]
    assert [first_none(actual, r) for r in BIT] == [F(1, 2), F(1, 4)]
    print("atoms", len(after), "retained", mixture["retained"])
    print("weak original", original["weak"], "sampled", mixture["weak"])
    print("discordant", mixture["discordant"], "L", original["L"])


if __name__ == "__main__":
    main()
