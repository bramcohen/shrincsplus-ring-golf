"""Lossless variable-width encoding for sharedRawRankGroup at 315d20a4c."""
import base64
from hashlib import sha256
import re
import subprocess
s = subprocess.check_output(['git', 'show', '315d20a4c:src/Uniform2752FinalPProductEBankDefs.lean']).decode()
s = s.split('def sharedRawRankGroup')[1].split('| _, _, _, _')[0]
g = {tuple(map(int, args.split(', '))): [int(t, 16) for t in re.findall('0x[0-9a-f]+', edges)] for args, edges in re.findall('\\| ([\\d, ]+) => \\[([^\\]]+)\\]', s)}


def unpack(t):
    m = t >> 8 & 2097151
    t >>= 29
    for i in range(21):
        if m >> i & 1:
            yield (t % (1 << 60))
            t >>= 60
        else:
            yield 0
    assert not t
assert len(g) == 234 and sum(map(len, g.values())) == 5138
masks = sorted({t >> 8 & 2097151 for ts in g.values() for t in ts})
assert len(masks) <= 128


def encode(ts):
    n = 0
    data = 0

    def put(v, w):
        nonlocal n, data
        assert 0 <= v < 1 << w
        data |= v << n
        n += w
    put(len(ts), 6)
    for t in ts:
        put(t % 256, 8)
        put(masks.index(t >> 8 & 2097151), 7)
        for v in unpack(t):
            if v:
                j = (v.bit_length() - 1) // 2
                put(j, 5)
                put(v, 2 * j + 2)
    return base64.b85encode(data.to_bytes(4 * ((n + 31) // 32), 'little'))


def decode(s):
    data = int.from_bytes(base64.b85decode(s), 'little')

    def get(w):
        nonlocal data
        v = data % (1 << w)
        data >>= w
        return v
    out = []
    for _ in range(get(6)):
        t = get(8)
        m = masks[get(7)]
        t |= m << 8
        for j in range(m.bit_count()):
            v = get(2 * get(5) + 2)
            assert 0 < v < 1 << 60
            t |= v << 29 + 60 * j
        out.append(t)
    assert data == 0
    return out
rows = []
for k, ts in g.items():
    blob = encode(ts)
    assert decode(blob) == ts and len(blob) % 5 == 0
    assert b'"' not in blob and b'\\' not in blob
    rows.append(blob)
table = str(masks).encode()
print(len(masks), len(table), sum(map(len, rows)), max(map(len, rows)))
print(sha256(b'\n'.join([table, *rows]) + b'\n').hexdigest())
