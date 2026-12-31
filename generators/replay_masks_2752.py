"""Certify the finite support of the low replay masks against WidthRun."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import runpy

codec = runpy.run_path(str(Path(__file__).with_name('image_streams_2752.py')))
SRC = Path(__file__).resolve().parents[1] / 'src'
PIN = 'dcc38288c4bf23da10ac8887b53ec7e7039464cca70e6e5473c7fba808eee6d1'
WIDTH = 4374
CASES = [(1 << 22) - (1 << j) for j in range(23)] + [1, 2, 4]


def originals():
    masks = {}
    for p in SRC.glob('Uniform2754PairedLowWidthRun*.lean'):
        text = p.read_text()
        if 'def mask :' not in text:
            continue
        q, d, b = map(int, re.search(
            r'def raw := (?:trimStage|stage) \S+ (\d+) (\d+) (\d+) source', text).groups())
        assert d == 8 + (q >= 26) and (q, b) not in masks
        assert f'WidthRun{q}B{b}.' in text or f'WidthRun{q}B{b}\n' in text
        z = int(re.search(r'def mask : Nat := (0x[0-9a-f]+)', text)[1], 16)
        assert z.bit_length() <= WIDTH
        masks[q, b] = z
    assert len(masks) == 198
    return masks


def pack(xs, width):
    word = sum(x << (i*width) for i, x in enumerate(xs))
    return word.to_bytes((width*len(xs)+7)//8, 'little')


def generate(masks):
    v = [CASES.index(sum((masks[q, b] >> i & 1) << (q-7) for q in range(7, 29)))
         for b in range(2, 11) for i in range(WIDTH)]
    counts = Counter(v)
    assert [counts[j] for j in (22, 0, 23, 24, 25)] == [25631, 3947, 38, 16, 6]
    assert all(j <= 22 or i//WIDTH == 1 for i, j in enumerate(v))
    used = [j for j in v if j != 22]
    raw = (pack([j != 22 for j in v], 1) + pack([j != 0 for j in used], 1)
           + pack([j for j in used if j], 5))
    return codec['encode'](raw)


def restore(s):
    raw = codec['decode'](s)
    assert len(raw) == 12756
    presence = int.from_bytes(raw[:4921], 'little')
    changed = int.from_bytes(raw[4921:6638], 'little')
    values = int.from_bytes(raw[6638:], 'little')
    n = r = 0
    out = {(q,b): 0 for q in range(7,29) for b in range(2,11)}
    for b in range(2, 11):
        for i in range(WIDTH):
            if not (presence >> ((b-2)*WIDTH+i) & 1):
                continue
            j = 0
            if changed >> n & 1:
                j = values >> (5*r) & 31
                r += 1
                assert 1 <= j <= 25 and j != 22
            n += 1
            for q in range(7, 29):
                active = q-7 >= j if j < 22 else q-7 == j-23
                if active:
                    out[q,b] |= 1 << i
    assert (n,r) == (13735,9788)
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    parser.add_argument('--check-source', action='store_true')
    args = parser.parse_args()
    original = originals()
    text = generate(original)
    assert restore(text) == original
    assert hashlib.sha256(text.encode()).hexdigest() == PIN
    if args.check_source:
        source = (SRC / 'ExactMaskThreshold2752.lean').read_text()
        data = codec['decode'](text)
        for name, word in zip(('presence', 'changed', 'values'),
                              (data[:4921], data[4921:6638], data[6638:]), strict=True):
            value = int.from_bytes(word, 'little')
            assert f'def {name} : Nat := {hex(value)}' in source.splitlines()
    if args.out:
        args.out.write_text(text)
    print(len(original), sum(z.bit_count() for z in original.values()), len(text), PIN)
