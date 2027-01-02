"""Build a separate source tree with bounded-search LZ encodings and verify the bytes."""
import base64
from collections import Counter, deque
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_families_2752 import GROUPS, inflate


def decode(data, short):
    out = bytearray()
    i = 0
    while i < len(data):
        tag = data[i]
        i += 1
        if tag < (32 if short else 128):
            assert i + tag < len(data)
            out.extend(data[i:i + tag + 1])
            i += tag + 1
            continue
        if tag < 128:
            d = 256 * (tag % 4) + data[i] + 1
            length = (tag - 32) // 4 + 2
            i += 1
        else:
            d = data[i] * 256 + data[i + 1]
            length = tag - 125
            i += 2
        assert 0 < d <= len(out)
        for _ in range(length):
            out.append(out[-d])
    return bytes(out)


def encode(data, short):
    n = len(data)
    prev = [-1] * n
    near = [-1] * n
    triples, pairs = {}, {}
    for i in range(n):
        key = data[i:i+3]
        prev[i] = triples.get(key, -1)
        triples[key] = i
        if short:
            key = key[:2]
            near[i] = pairs.get(key, -1)
            pairs[key] = i
    costs = [0] * (n+1)
    steps = [None] * n
    literals = deque()
    for i in range(n-1, -1, -1):
        limit = i + (32 if short else 128)
        while literals and literals[0][1] > limit:
            literals.popleft()
        score = costs[i+1] + i+1
        while literals and literals[-1][0] >= score:
            literals.pop()
        literals.append((score, i+1))
        score, end = literals[0]
        best = score - i + 1
        step = (end, 0, 0)
        j = prev[i]
        small, large = 1, 2
        if short and near[i] >= 0 and i-near[i] <= 1024:
            small, ds = 2, i-near[i]
        for _ in range(12):
            if j < 0 or i-j > 65535:
                break
            length = 3
            while length < 130 and i+length < n and data[i+length] == data[j+length]:
                length += 1
            if short and i-j <= 1024 and length > small:
                small, ds = min(length, 25), i-j
            if length > large:
                large, dl = length, i-j
            if large == 130:
                break
            j = prev[j]
        if small >= 2:
            tail = min(costs[i+2:i+small+1])
            if tail+2 < best:
                best = tail+2
                step = (costs.index(tail, i+2, i+small+1), ds, 2)
        if large >= 3:
            tail = min(costs[i+3:i+large+1])
            if tail+3 < best:
                best = tail+3
                step = (costs.index(tail, i+3, i+large+1), dl, 3)
        costs[i], steps[i] = best, step
    i = 0
    out = bytearray()
    while i < n:
        end, d, kind = steps[i]
        k = end-i
        if kind == 0:
            out.append(k-1)
            out.extend(data[i:end])
        elif kind == 2:
            out.extend((32+4*(k-2)+(d-1)//256, (d-1)%256))
        else:
            out.extend((k+125, d//256, d%256))
        i = end
    text = base64.b85encode(out)
    if decode(base64.b85decode(text), short) != data:
        raise ValueError("round trip")
    return text


def recode(src, family):
    if family == "Frames":
        def frame(hit):
            number = int(hit[0], 16)
            raw = number.to_bytes((number.bit_length()+7)//8, "little")
            text = encode(raw, True)
            assert int.from_bytes(decode(base64.b85decode(text), True), "little") == number
            replacement = b'(eval% (Alias29.Streams.decodeShort "' + text + b'" [' + str(len(raw)).encode() + b']).headD 0)'
            packed = len(base85.encode_b85(number)) + len(b'(Uniform2752.Base85.decodeNat "")')
            return replacement if len(replacement) < min(len(hit[0]), packed) else hit[0]
        changed = re.sub(rb'\b0x[0-9a-fA-F]{32,}\b', frame, src)
        return b'import ImageStreamCodec2752\n' + changed if changed != src else src

    # Apply a single decoder consistently within each source file.
    def ordinary(hit):
        return b'"' + min(hit[1], encode(inflate(hit[1]), False), key=len) + b'"'

    def compact(hit):
        return b'"' + encode(inflate(hit[1]), True) + b'"'

    pattern = rb'"([^"\n]{20,})"'
    if len(re.findall(pattern, src)) != src.count(b"Alias29.Streams.decode "):
        raise ValueError("expected one literal per stream")
    full = re.sub(pattern, ordinary, src)
    small = re.sub(pattern, compact, src).replace(b"Alias29.Streams.decode ", b"Alias29.Streams.decodeShort ")
    return min(full, small, key=len)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        import hashlib
        digest = hashlib.sha256()
        tests = [b"", b"x", b"xx", b"aba" * 35, bytes(range(256)) * 3,
                 b"x" * 512, bytes(range(251)) * 5 + b"test" * 3]
        for sample in tests:
            for short in (False, True):
                encoded = encode(sample, short)
                digest.update(encoded + b"\n")
                if not short and inflate(encoded) != sample:
                    raise ValueError("ordinary decoder mismatch")
        print("streams", 2 * len(tests), digest.hexdigest())
        sys.exit(0)
    source, output, packer = map(Path, sys.argv[1:])
    sys.path.insert(0, str(packer / "generators"))
    import Base85PackR3 as base85
    output.mkdir()
    counts = Counter()
    for family, pattern in GROUPS.items():
        before = after = changed = 0
        for path in sorted(source.glob("*.lean")):
            if not re.fullmatch(pattern, path.stem):
                continue
            data = path.read_bytes()
            new = recode(data, family)
            (output / path.name).write_bytes(new)
            counts[family] += len(data) - len(new)
            before += len(base85.pack_hex_literals(data.decode(), min_hex_digits=32)[0].encode())
            after += len(base85.pack_hex_literals(new.decode(), min_hex_digits=32)[0].encode())
            changed += new != data
        print(family, "raw delta", counts[family], "changed", changed,
              "R3", before, after, before-after, flush=True)
    for path in source.rglob("*.lean"):
        dst = output / path.relative_to(source)
        if not dst.exists():
            dst.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(path, dst)
