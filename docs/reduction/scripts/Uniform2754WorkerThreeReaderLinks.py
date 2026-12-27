"""Exact price and order checks for WorkerThreeReaderLinks.

Python 3.11+, assertions enabled. Tests synthetic links and HT3 limb packing.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import sys


def key_requests(source):
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from Uniform2754WorkerThreeSignerVisit import Keygen

    vm = Keygen(source)
    vm.x[3], vm.x[17], vm.x[18] = 0xB2000, 0x20000, 0x20100
    vm.put(vm.x[3], 0x1020)

    def check(x, y, miss=False):
        vm.put(vm.x[17], x, 16)
        vm.put(vm.x[18], y, 16)
        vm.put(vm.x[17] + 16, 1)
        vm.put(vm.x[18] + 16, 1)
        calls = []
        a = x + (y << 128)
        b = a ^ ((1 << 256) - 1)

        def reply(packet):
            calls.append(packet)
            return (a, b, 0)[len(calls) - 1]

        vm.run(0x1728 if miss else 0x1710, 0x10AC, reply=reply, limit=44)
        assert calls == [
            0x80003200 + (0 if miss else a << 128),
            0x80003A00 + (a << 128),
            0x280003A00 + (b << 128),
        ]

    return check


def key_pairs(source=None):
    check = key_requests(source) if source is not None else None
    limb = 1 << 64
    bound = 131 << 120
    assert bound < limb**2

    def merge(x, y):
        assert 0 <= x < limb**2 and 0 <= y < limb**2
        return (0x80003200, 0, x % limb, x // limb, y % limb, y // limb, 0, 0)

    def decode(packet):
        data = b"".join(w.to_bytes(8, "little") for w in packet[2:6])
        return int.from_bytes(data[:16], "little"), int.from_bytes(data[16:], "little")

    for i in range(256):
        x, y = (1 << i) % limb**2, (1 << i) // limb**2
        request = merge(x, y)
        assert request[2 + i // 64] == 1 << (i % 64)
        assert decode(request) == (x, y)
        if check:
            check(x, y)
    assert decode(merge(0, 0)) == (0, 0)
    pairs = set()
    for r, low in product(range(131), (0, (1 << 120) - 1)):
        x = (r << 120) + low
        y = bound - 1 - x
        assert x < bound and y < bound
        assert decode(merge(x, y)) == (x, y)
        assert decode(merge(y, x)) == (y, x)
        if check:
            check(x, y)
            check(y, x)
        pairs.add((x, y))
    assert len(pairs) == 262
    print("HT3 merge", 256, "bit positions,", len(pairs), "boundary pairs in both orders")
    if check:
        check(1, bound - 1, miss=True)
        print("Keygen root traces", 256 + 2 * len(pairs) + 1)


def bounds():
    size = 1 << 128
    f = F(1, size)
    m = F(((1 << 64) + 130) // 131, 1 << 185)
    c = (F(256, 131) + F(1, 1 << 51)) * f
    modulus = size // 5
    k = (size * size + modulus - 1) // modulus
    assert 5 * modulus + 1 == size and k == 5 * size + 6
    end = {2: 4 * m, 3: F(k, size * size)}
    for r, h in end.items():
        assert h < 1 - (1 - c) ** r
        # The reserve inequality is affine in the unused weight w.
        for X, w in product((c, F(1)), (F(0), F(1))):
            assert f >= w * ((1 - X + f) - (1 - h) / (1 - c) ** (r - 1))
            assert f >= w * ((1 - X + f) - (1 - c))
    assert end[2] + 3 * end[3] < 20 * f
    assert (end[2] + 3 * end[3]) / 4 < 5 * f
    assert 5 * f * f + f * f + m**3 < 7 * f * f < 17 * f * f + F(4, 1 << 272)
    print("r=2 and r=3, both reserve endpoints, reverse coefficient below 5")


def classify(times):
    if times[0] < times[1] and (len(times) == 2 or times[1] < times[2]):
        return "ordered"
    if len(times) == 2 or times[2] < times[1]:
        return "last before penultimate"
    if times[1] < times[0] < times[2]:
        return "middle first and initial before last"
    assert times[1] < times[2] < times[0]
    return "middle first and initial after last"


def histories(r):
    # Two distinct request addresses at every stage. All possible links
    # to the next stage, including coincident answers. Terminal targets
    # are tested on the first read regardless of the incoming path count.
    nodes = tuple(product(range(r), range(2)))
    orders = Counter()
    runs = charged = multiple = 0
    for links in product(range(2), repeat=2 * (r - 1)):
        paths = []
        for start in range(2):
            path = [(0, start)]
            for stage in range(r - 1):
                path.append((stage + 1, links[2 * stage + path[-1][1]]))
            paths.append(path)
        for walk in permutations(nodes):
            runs += 1
            index = {v: i for i, v in enumerate(walk)}
            prior = set()
            triggered = set()
            balance = 0
            for v in walk:
                if v[0] < r - 1:
                    balance += 1
                else:
                    matches = [
                        path
                        for path in paths
                        if path[-1] == v
                        and all(t in prior for t in path[:-1])
                        and (r == 2 or index[path[0]] < index[path[1]])
                    ]
                    if matches:
                        charged += 1
                        multiple += len(matches) > 1
                        balance -= r - 1
                        triggered.add(v)
                assert balance >= 0
                prior.add(v)
            for path in paths:
                times = tuple(index[v] for v in path)
                relative = tuple(sorted(range(r), key=times.__getitem__))
                orders[relative] += 1
                case = classify(times)
                if case == "ordered":
                    assert path[-1] in triggered
    assert len(orders) == (2 if r == 2 else 6)
    assert len(set(orders.values())) == 1
    assert multiple > 0
    print(
        "length",
        r,
        "runs",
        runs,
        "orders",
        len(orders),
        "charges",
        charged,
        "multiple",
        multiple,
    )


def bit(words, index):
    return (words >> index) & 1


def record(enabled, table):
    # Four addresses per nonce (two inputs at each of the two stages).
    # At a successful site stop on the first terminal one. Otherwise freeze.
    mask = 0
    selected = None
    if enabled:
        for base in (0, 4):
            first = base + 1
            second = base + 2 + bit(table, first)
            mask |= (1 << first) | (1 << second)
            if bit(table, second):
                selected = base
                break
    if selected is None:
        mask = 255
    # The key stages have two inputs each. Input zero is the default pair.
    key = []
    x = enabled
    for base in (8, 10, 12):
        address = base + x
        mask |= 1 << address
        x = bit(table, address)
        key.append(x)
    return mask, table & mask, selected, tuple(key)


def prepared(enabled, atom):
    # Reconstruct the response map from the selected append history or the
    # frozen block, plus the key path. Compare against the original mask.
    mask, fixed, selected, key = atom
    if selected is None:
        replies = {a: bit(fixed, a) for a in range(8)}
    else:
        replies = {}
        for nonce in range(0, selected + 1, 4):
            first = nonce + 1
            reply = bit(fixed, first)
            replies[first] = reply
            replies[nonce + 2 + reply] = int(nonce == selected)
    x = enabled
    for stage, word in enumerate(key):
        replies[8 + 2 * stage + x] = word
        x = word
    assert replies == {a: bit(fixed, a) for a in range(14) if bit(mask, a)}
    return selected, key, replies


def play(enabled, data, tape):
    selected, (family, early, target), replies = data
    # The key replies set the family, order and nonce. The tape cannot
    # decide whether a site is frozen or which records are prescribed.
    if family:
        base, length, start = 4 * target, 2, early
        goal = None if selected is None else 1
    else:
        base, length, start = 8, 3, 1 - enabled
        goal = target
    cache = {}
    moves = []

    def ask(s, address):
        if address not in cache:
            if address in replies:
                word = replies[address]
            else:
                moves.append((address, s))
                word = bit(tape, s)
            cache[address] = (word, s)
        return cache[address][0]

    probe = base + 2 * (length - 1) + target if early else base + start
    ask(0, probe)
    # The private step can consult its record only. Check both the genuine
    # lookup and absence of a private reply at an unqueried free address.
    private = 8 + enabled
    free_input = 10 + (1 - family)
    assert {private, free_input}.isdisjoint(cache)
    assert replies[private] == family and replies.get(free_input) is None
    assert private not in cache and free_input not in cache
    x = start
    chain = []
    for j in range(length):
        address = base + 2 * j + x
        chain.append(address)
        x = ask(2 + j, address)
    if length == 2:
        word = ask(4, private)
        assert word == family and cache[private][1] == 4
    ask(5, probe)
    assert cache[probe][1] == 0

    case = "no match"
    if x == goal:
        free = [a not in replies for a in chain]
        if not free[0]:
            assert not any(free)
            if family:
                assert base == selected and start == 1
            case = "prescribed"
        elif not all(free):
            j = free.index(False)
            prev = chain[j - 1] ^ 1
            assert replies[prev] == cache[chain[j - 1]][0]
            case = "equal intermediate"
        else:
            times = [cache[a][1] for a in chain]
            case = "ordered" if times == sorted(times) else "reverse"
    return cache, moves, case


def sampling():
    cases = Counter()
    atoms = pairs = 0
    for enabled in (0, 1):
        fibres = {}
        for table in range(1 << 14):
            fibres.setdefault(record(enabled, table), []).append(table)
        seen = bytearray(1 << 20)
        atoms += len(fibres)
        for atom, tables in fibres.items():
            assert len(tables) == 1 << (14 - atom[0].bit_count())
            data = prepared(enabled, atom)
            for tape in range(64):
                cache, moves, case = play(enabled, data, tape)
                cases[case] += len(tables)
                for table in tables:
                    new, spare = table, tape
                    for a, s in moves:
                        diff = bit(table, a) ^ bit(tape, s)
                        new ^= diff << a
                        spare ^= diff << s
                    assert record(enabled, new) == atom
                    assert all(bit(new, a) == w for a, (w, _) in cache.items())
                    index = (new << 6) | spare
                    assert not seen[index]
                    seen[index] = 1
                    pairs += 1
        assert all(seen)
    assert len(cases) == 5
    print("Record classes", atoms, "table-tape pairs", pairs, dict(cases))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--image", action="store_true", help="read KeygenImage2752.lean on stdin")
    key_pairs(sys.stdin.read() if parser.parse_args().image else None)
    bounds()
    histories(2)
    histories(3)
    sampling()
