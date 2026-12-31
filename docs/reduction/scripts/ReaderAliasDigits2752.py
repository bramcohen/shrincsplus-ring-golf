"""Reproduce the G9.8 payload comparison from a git tree, without running Lean."""
import base64
import hashlib
import re
import subprocess

tree = "cae8a714ff:src"
names = subprocess.check_output(["git", "ls-tree", "--name-only", tree], text=True).splitlines()
literals = []
for name in sorted(names):
    if name.startswith(("Alias29Eval", "Alias29CachedRows")) and name.endswith(".lean"):
        source = subprocess.check_output(["git", "show", tree + "/" + name])
        literals.extend(re.findall(rb"0x[0-9a-fA-F]{40,}", source))
keys = sorted(set(literals))
assert (len(literals), sum(map(len, literals)), len(keys)) == (1050, 1797779, 592)
baseline = bytearray()
stream = bytearray()
slots = zeros = max_count = max_bits = 0
for key in keys:
    x = int(key, 16)
    size = (x.bit_length() + 7) // 8
    baseline.extend(size.to_bytes(2, "big") + x.to_bytes(size, "big"))
    n = (x.bit_length() + 135) // 136
    stream.append(n)
    slots += n
    max_count = max(max_count, n)
    for _ in range(n):
        v = x % (1 << 136)
        x >>= 136
        max_bits = max(max_bits, v.bit_length())
        if not v:
            zeros += 1
            stream.append(0)
            continue
        i = ((v & -v).bit_length() - 1) // 8
        j = (v.bit_length() + 7) // 8
        assert 0 <= i < j <= 16
        stream.append(1 + j * (j - 1) // 2 + i)
        stream.extend((v >> (8 * i)).to_bytes(j - i, "little"))
    assert x == 0

blob = base64.b85encode(stream)
data = base64.b85decode(blob)
pos = 0
for key in keys:
    count = data[pos]
    pos += 1
    value = 0
    for k in range(count):
        tag = data[pos]
        pos += 1
        if tag:
            hi = next(j for j in range(1, 17) if tag <= j * (j + 1) // 2)
            lo = tag - 1 - hi * (hi - 1) // 2
            coeff = int.from_bytes(data[pos:pos + hi - lo], "little")
            pos += hi - lo
            value += coeff << (8 * lo + 136 * k)
    assert value == int(key, 16)
assert pos == len(data)
print(slots, zeros, max_count, max_bits)
print(len(base64.b85encode(baseline)), len(data), len(blob), hashlib.sha256(blob).hexdigest())
