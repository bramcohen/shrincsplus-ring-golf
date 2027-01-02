"""Test reversible byte predictors on the RT-01 S1b streams."""
from collections import Counter
from pathlib import Path
import re
import sys
import zlib

sys.path.insert(0, str(Path(__file__).parent))
from size_families_2752 import inflate, read_sources
from size_recode_2752 import encode


def transform(raw, stride, delta, transpose):
    data = raw
    if delta:
        data = raw[:stride] + bytes((x-y) % 256 for x, y in zip(raw[stride:], raw))
    if transpose:
        data = b"".join(data[i::stride] for i in range(stride))
    return data


def restore(encoded, stride, delta, transpose):
    data = bytearray(encoded)
    if transpose:
        width = len(data) // stride
        for i in range(stride):
            data[i::stride] = encoded[i*width:(i+1)*width]
    if delta:
        for i in range(stride, len(data)):
            data[i] = (data[i] + data[i-stride]) % 256
    return bytes(data)


def test(width, payload):
    raw = inflate(payload)
    candidates = []
    for stride in sorted({1, 2, 4, 8, width}):
        for delta, transpose in [(True, False), (False, True), (True, True)]:
            if transpose and (stride == 1 or len(raw) % stride):
                continue
            transformed = transform(raw, stride, delta, transpose)
            assert restore(transformed, stride, delta, transpose) == raw
            candidates.append((len(zlib.compress(transformed, 6)), stride, delta, transpose))
    _, *params = min(candidates)
    ordinary = min(len(payload), len(encode(raw, False)))
    transformed = transform(raw, *params)
    trial = encode(transformed, False)
    assert restore(inflate(trial), *params) == raw
    return len(payload), ordinary, min(ordinary, len(trial)), int(len(trial) < ordinary)


totals = {}
for family, sources in read_sources():
    if family != "Load":
        continue
    for src in sources:
        lengths = iter(re.findall(rb"decode (\w+)Stream \(List.replicate (\d+) (\d+)\)", src))
        for name, payload in re.findall(rb'private def (\w+)Stream : String := "([^"]+)"', src):
            tag = name.decode()
            width = 8
            if tag != "misc":
                label, n, stride = next(lengths)
                width = int(stride)
                assert name == label and len(inflate(payload)) == int(n) * width
            acc = totals.setdefault(tag, Counter())
            acc.update(dict(zip(("original", "ordinary", "best", "wins"), test(width, payload))))
            acc["count"] += 1
        assert next(lengths, None) is None
for tag, acc in sorted(totals.items()):
    print(tag, acc["count"], acc["original"], acc["ordinary"], acc["best"], acc["wins"])
