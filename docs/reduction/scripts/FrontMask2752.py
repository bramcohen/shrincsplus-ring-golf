"""Compute a q=29 menu dictionary by prefix and compare all weights to the table."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as s
import RetainedFrontSieve2752 as ref


def paths():
    for path, gap in s.short_sets():
        if len(path) == 3 and gap == 0:
            continue
        a, z, first, ivs = s.classify(path)
        c = s.mandatory(29, s.images(ivs), (a < 0) + (z < 0))
        yield path, (len(path), gap, c), s.fee(a, z), 7*first+z+1


def main():
    dictionary = sorted({item for _, item, _, _ in paths()})
    index = {item: j for j, item in enumerate(dictionary)}
    assert len(dictionary) == 231
    parts = defaultdict(Counter)
    for path, item, fee, col in paths():
        bit = 1 << index[item]
        assert dictionary[index[item]] == item
        for rest, ages, mult in s.delete(path):
            parts[path[0]][rest, ages, mult, col, fee] |= bit

    merged = Counter()
    occurrences = Counter()
    for part in parts.values():
        for key, mask in part.items():
            merged[key] |= mask
            occurrences[key] += 1
    pending = Counter()
    closed = Counter()
    peak = carry = col_peak = col_carry = immediate = 0

    def last(key):
        return min(23, key[0][0]) if key[0] else 23

    def largest_column():
        return max(Counter(key[3] for key in pending).values(), default=0)

    assert set(parts) == set(range(24))
    for prefix in range(24):
        for key, mask in parts[prefix].items():
            assert prefix <= last(key)
            immediate += int(prefix == last(key))
            pending[key] |= mask
        peak = max(peak, len(pending))
        col_peak = max(col_peak, largest_column())
        for key in list(pending):
            if last(key) == prefix:
                assert key not in closed
                closed[key] = pending.pop(key)
        carry = max(carry, len(pending))
        col_carry = max(col_carry, largest_column())
    assert closed == merged and not pending
    print('all peak carry, column peak carry, immediate', peak, carry, col_peak, col_carry, immediate)
    weights = Counter()
    for (_, ages, mult, col, fee), mask in merged.items():
        weights[len(ages), mask, col] += mult*fee
    oracle = Counter()
    for col in ref.COLS:
        for j, weight in ref.agg(col):
            i, menu = ref.keyl[j]
            mask = sum(1 << index[x] for x in set(menu))
            oracle[i, mask, col] += weight
    assert weights == oracle

    pairs = sorted({(i, mask) for i, mask, _ in weights})
    addresses = {pair: j for j, pair in enumerate(pairs)}
    assert len(pairs) == 2938 and len(weights) == 7949
    data = bytearray()
    for m, g, c in dictionary:
        assert 0 <= m < 8 and 0 <= g < 64 and 0 <= c+32 < 128
        data.extend((m << 13 | g << 7 | (c+32)).to_bytes(2, 'little'))
    for i, mask in pairs:
        assert 0 <= i < 8 and 0 < mask < 1 << 231
        data.extend((i << 231 | mask).to_bytes(30, 'little'))
    for (i, mask, col), weight in sorted(weights.items()):
        j = addresses[i, mask]
        assert j < 4096 and 0 <= col < 32 and 0 < weight < 1 << 31
        word = j << 36 | col << 31 | weight
        assert (pairs[word >> 36], (word >> 31) & 31, word % (1 << 31)) == ((i, mask), col, weight)
        data.extend(word.to_bytes(6, 'little'))
    print('prefixes partial keys merged keys', len(parts), sum(map(len, parts.values())), len(merged))
    print('overlap max prefixes', sum(x > 1 for x in occurrences.values()), max(occurrences.values()))
    print('triples menus weights', len(dictionary), len(pairs), len(weights))
    print('binary bytes sha256', len(data), sha256(data).hexdigest())


if __name__ == '__main__':
    main()
