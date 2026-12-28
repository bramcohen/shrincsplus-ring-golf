"""Count indexed upper-rate digits. Merge output flags only when the price ignores them."""

from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_round_rates import check, replay, quantized
from types import SimpleNamespace


def compact(deck):
    def table(f, pooled):
        if pooled and f == 0:
            return {}
        src = deck[f].pool if pooled else deck[f].fine
        ans = {}
        for key, rows in src.items():
            j = sum(key[1:])
            flagless = f >= 6 and (pooled or j >= 9)
            sums = defaultdict(int)
            for flag, *rest, value in rows:
                sums[(0 if flagless else flag, *rest)] += value
            ans[key] = [(*k, v) for k, v in sums.items() if v]
        return ans

    return {f: SimpleNamespace(radix=d.radix, fine=table(f, False), pool=table(f, True))
            for f, d in deck.items()}


def tri(j):
    return j*(j+1)//2


def key_of(f, pooled, key, o, tag):
    i, k, *split = key
    d = sum(split)
    j = k + d
    flags = 2*i + o
    assert 0 <= flags < 4 and 0 <= j <= 28
    if pooled:
        assert f > 0 and len(split) == 1 and not tag
        return 4*435*(f-1) + 4*(tri(j)+k) + flags
    e, l = split
    assert 0 <= e <= d
    if f == 0:
        assert d == 0
        return 8*k + 2*flags + tag//2
    if f < 6:
        assert j <= 10 and tag in (0, 2)
        rank = j*(j+1)*(j+2)//6 + tri(d) + e
        return 8*(29+(f-1)*286+rank) + 2*flags + tag//2
    assert not tag and k <= 3
    return 8*(29+5*286) + 4*((f-6)*1740 + 4*(tri(d)+e) + k) + flags


def code(v):
    shift = max(0, (v-1).bit_length()-12)
    x = (shift << 11) + ((v-1) >> shift) + 1
    assert 0 < x < 2**21 and decode(x) == quantized(v, 12)
    return x


def decode(x):
    q, r = divmod(x, 2048)
    return x if q < 2 else (2048+r) << (q-1)


def layout(deck, pooled, capture=None):
    size = 9*4*435 if pooled else 8*(29+5*286) + 4*4*1740
    header = [0]*size
    body = []
    for f, rates in sorted(deck.items()):
        table = rates.pool if pooled else rates.fine
        for key, rows in sorted(table.items()):
            entries = defaultdict(dict)
            for o, s, *tag, v in rows:
                index = key_of(f, pooled, key, o, sum(tag))
                assert s not in entries[index]
                entries[index][s] = v
            for index, xs in sorted(entries.items()):
                start = min(xs)
                assert 0 <= index < size and not header[index]
                assert max(xs)-start+1 == len(xs) and max(xs) <= sum(key[1:])
                header[index] = (len(body) << 10) + (start << 5) + len(xs)
                body.extend(code(xs[s]) for s in sorted(xs))
    assert len(body) < 2**18 and max(header) < 2**28
    # Enumerate even absent rows, including the flag lanes removed in compact.
    seen = set()
    values = {f: {} for f in deck}
    for f, rates in deck.items():
        if not f and pooled:
            continue
        table = rates.pool if pooled else rates.fine
        top = 10 if not pooled and 1 <= f < 6 else 28
        for k in range(4 if f >= 6 and not pooled else top+1):
            for d in range(1 if f == 0 else top-k+1):
                for e in range(1 if pooled else d+1):
                    for i in (0, 1):
                        key = (i, k, d) if pooled else (i, k, e, d-e)
                        got = []
                        for o in (0, 1):
                            for t in ((0, 2) if not pooled and f < 6 else (0,)):
                                pos = key_of(f, pooled, key, o, t)
                                assert pos not in seen
                                seen.add(pos)
                                h = header[pos]
                                first = (h >> 5) % 32
                                for j in range(h % 32):
                                    assert first + j <= k+d
                                    val = decode(body[(h >> 10)+j])
                                    assert val == quantized(val, 12)
                                    tag = (t,) if not pooled and f < 6 else ()
                                    got.append((o, first+j, *tag, val))
                        want = [(*r, quantized(v, 12)) for *r, v in table.get(key, ())]
                        assert sorted(want) == sorted(got)
                        if got:
                            values[f][key] = got
        assert {k for k, rows in table.items() if rows} == values[f].keys()
    assert all(j in seen or not h for j, h in enumerate(header))
    digits = (28*size + 21*len(body)+3)//4
    if capture is not None:
        capture[0].extend(header)
        capture[1].extend(body)
        return values
    print("Pool" if pooled else "Fine", "headers", size, "entries", len(body), "digits", digits)
    return values


def main(deck):
    reduced = compact(deck)
    fine = layout(reduced, False)
    pool = layout(reduced, True)
    check({f: SimpleNamespace(radix=d.radix, fine=fine[f], pool=pool[f]) for f, d in reduced.items()})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main(replay.R.generate(verify=True))
