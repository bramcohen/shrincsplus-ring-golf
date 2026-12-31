"""Reproduce the two image streams from the original Lean literal modules.

The first stream concatenates the six unpack arguments. The second contains
only signer instructions. All offsets and integers in the input images are
little endian. Copy distances in the compressed representation are big endian.
"""
import argparse
import base64
import hashlib
from pathlib import Path
import re
import subprocess
import runpy

SRC = Path(__file__).resolve().parents[1] / 'src'
FIELDS = (4480, 1424, 128, 5428, 13288, 7372)
PINS = {
    'fields': ('7dfa27a3bc69d80a6985e17bd01273a89a79b729fda4de3686e37577726d2928',
               '7c9fc2da1856291bb522df63e36c8b6d0c6253e8a2cafbba78914bdd9ba11ff9'),
    'chunks': ('e630c19ed85f6f5418311718c2673e8c75ec0f7f30905b6847806036c58da715',
               '651c43965ff86929e568287393b4dc93fa1e23f114017a600227672a1773f1cf'),
}


def reference(name):
    base = '027fe2d8420f1a2b85bbc220dced730450510188'
    return subprocess.check_output(['git', 'show', base + ':src/' + name], cwd=SRC).decode()


def originals():
    fields = reference('Alias29Images.lean')
    matches = re.findall(r'unpack (\d+) (\d+) (0x[\da-f]+)', fields)
    assert tuple(int(w)*int(n)//8 for w, n, _ in matches) == FIELDS
    yield 'fields', b''.join(int(x, 16).to_bytes(size, 'little')
                             for (_, _, x), size in zip(matches, FIELDS, strict=True))
    sign = reference('SignImage2752.lean')
    code = sign.split('def code :')[1].split('def payload')[0]
    blocks = re.findall('0x[0-9a-f]+', code)
    yield 'chunks', b''.join(int(x, 16).to_bytes(size, 'little')
                             for x, size in zip(blocks, [256]*124+[112], strict=True))


def legacy_encode(data):
    """Minimize length by reverse induction with an ordered list of prefixes."""
    n = len(data)
    assert n < 65536
    order = sorted(range(n), key=lambda i: data[i:i+130])
    prev = [-1]*n
    following = [-1]*n
    for i, j in zip(order, order[1:]):
        prev[j], following[i] = i, j
    cost = [0]*(n+1)
    steps = [None]*n
    for i in reversed(range(n)):
        # All offsets greater than i have been removed. One neighbor
        # attains the maximum match length because prefixes are intervals.
        a, b = prev[i], following[i]
        if a >= 0:
            following[a] = b
        if b >= 0:
            prev[b] = a
        best = min((1+k+cost[i+k], i+k, 0) for k in range(1, min(128, n-i)+1))
        for j in (a, b):
            if j < 0:
                continue
            length = 0
            while length < min(130, n-i) and data[i+length] == data[j+length]:
                length += 1
            if length >= 3:
                best = min(best, min((3+cost[i+k], i+k, i-j) for k in range(3, length+1)))
        cost[i], steps[i] = best[0], best[1:]
    i = 0
    out = bytearray()
    while i < n:
        j, distance = steps[i]
        if distance:
            out.append(j-i+125)
            out.extend(distance.to_bytes(2, 'big'))
        else:
            out.append(j-i-1)
            out.extend(data[i:j])
        i = j
    assert len(out) == cost[0]
    return base64.b85encode(out).decode('ascii')


def legacy_decode(text):
    stream = base64.b85decode(text)
    out = bytearray()
    i = 0
    while i < len(stream):
        tag = stream[i]
        i += 1
        if tag < 128:
            out.extend(stream[i:i+tag+1])
            i += tag+1
        else:
            d = int.from_bytes(stream[i:i+2], 'big')
            assert 0 < d <= len(out)
            i += 2
            for _ in range(tag-125):
                out.append(out[-d])
    assert i == len(stream)
    return bytes(out)


short = runpy.run_path(str(Path(__file__).with_name('short_copy_2752.py')))
encode, decode = short['encode'], short['decode']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sign', action='store_true', help='check only the signer stream')
    parser.add_argument('--out', type=Path, help='write the ASCII streams outside source control')
    parser.add_argument('--check', action='store_true', help='verify both embedded Lean strings')
    parser.add_argument('--fields', action='store_true', help='check only the fields stream')
    args = parser.parse_args()
    for name, data in originals():
        if args.fields and name != 'fields':
            continue
        if args.sign and name != 'chunks':
            continue
        text = encode(data)
        raw, compressed = PINS[name]
        assert hashlib.sha256(data).hexdigest() == raw
        assert hashlib.sha256(text.encode()).hexdigest() == compressed
        assert decode(text) == data
        if args.check:
            code = (SRC / f'ImageStream{name.title()}2752.lean').read_text()
            assert re.findall(r'eval% decode "([^"]+)"', code) == [text]
        if args.out:
            args.out.mkdir(parents=True, exist_ok=True)
            (args.out / (name+'.b85')).write_text(text)
        print(name, len(data), len(text), compressed)


if __name__ == '__main__':
    main()
