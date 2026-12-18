"""Pack the six End.Layout stream tables with exact inverse and Lean checks."""
from __future__ import annotations

from math import gcd
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ALPHABET, RANK

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintLayout"
BASE = "Uniform2754ChainCompactRows"
IMPORT = f"import {HELPER}\n"
PAGE = re.compile(
    r"(?m)^  \| (\d+),(\d+),(\d+) => End\.expand (\d+) ⟨(0x[0-9a-f]+), (0x[0-9a-f]+)⟩$"
)
PACKED = re.compile(r'\(s9_stream% "([^"]+)"\)')


def require(test: bool, error: str) -> None:
    if not test:
        raise ValueError(error)


def source(i: int) -> str:
    return (ROOT / f"{BASE}{i}.lean").read_text(encoding="utf8")


def scalar(n: int) -> str:
    require(0 < n < 2**160, "scalar out of bounds")
    t = min(2, ((n & -n).bit_length() - 1) // 4)
    n >>= 4*t
    digits = []
    while n:
        n, d = divmod(n, 88)
        digits.append(ALPHABET[d])
    require(1 <= len(digits) <= 25, "scalar width out of bounds")
    return ALPHABET[26*t + len(digits)] + "".join(reversed(digits))


def encode(n: int, descriptor: int, stream: int) -> str:
    """Store common factors, then the nonzero quotients in each cell."""
    require(0 <= n <= 8, "unsupported page depth")
    offsets = descriptor.to_bytes(14, "little")
    widths = [b-a for a, b in zip(offsets, offsets[1:])]
    require(offsets[0] == 0 < offsets[-1] and all(0 <= w <= 20 for w in widths),
            "invalid layout offsets")
    data = [ALPHABET[w] for w in widths]
    count = (n+1)*(n+2)//2
    stride = offsets[-1]
    stream_bytes = stream.to_bytes(stride * count, "little")
    for j in reversed(range(count)):
        base = stride*j
        fields = [int.from_bytes(stream_bytes[base+a:base+b], "little")
                  for a, b in zip(offsets, offsets[1:])]
        mask = sum(1 << i for i, v in enumerate(fields) if v)
        require(mask < 88**2, "mask exceeds two digits")
        data.extend([ALPHABET[mask // 88], ALPHABET[mask % 88]])
        if mask:
            common = gcd(*fields)
            data.append(scalar(common))
            if mask.bit_count() != 1:
                data.extend(scalar(v // common) for v in fields if v)
    return "".join(data)


def decode(s: str) -> tuple[int, int, int]:
    require(len(s) > 13, "missing cells")
    pos = 0

    def digit() -> int:
        nonlocal pos
        require(pos < len(s) and s[pos] in RANK, "missing or invalid digit")
        pos += 1
        return RANK[s[pos-1]]

    def read() -> int:
        shift, size = divmod(digit(), 26)
        require(size > 0 and shift <= 2, "invalid scalar")
        v = 0
        for _ in range(size):
            v = v*88 + digit()
            require(v > 0, "leading zero digit")
        return v << (4*shift)

    offsets = [0]
    for _ in range(13):
        width = digit()
        require(width <= 20, "invalid column width")
        offsets.append(offsets[-1] + width)
    require(0 < offsets[-1] <= 255, "invalid stride")
    stream = cells = 0
    while pos < len(s):
        cells += 1
        require(cells <= 45, "too many cells")
        mask = digit()*88 + digit()
        stream <<= 8*offsets[-1]
        if mask:
            common = read()
            for i in range(13):
                if (mask >> i) & 1:
                    v = common if mask.bit_count() == 1 else common*read()
                    require(v < 1 << (8*(offsets[i+1]-offsets[i])), "field overflow")
                    stream += v << (8*offsets[i])
    return cells, int.from_bytes(bytes(offsets), "little"), stream

def generate(i: int, audit: bool = False) -> tuple[str, str]:
    original = source(i)
    keys = set()
    checks = []

    def pack(m: re.Match) -> str:
        k, r, depth, n = map(int, m.groups()[:4])
        key = (k, r, depth)
        require(n == k+depth and key not in keys, "unexpected or repeated key")
        keys.add(key)
        desc, stream = int(m[5], 16), int(m[6], 16)
        packed = encode(n, desc, stream)
        require(decode(packed) == ((n+1)*(n+2)//2, desc, stream), "stream did not round trip")
        term = f'(s9_stream% "{packed}")'
        checks.append(f"example : {term} = ({m[6]}:Nat) := rfl")
        return m[0].removesuffix(m[6] + "⟩") + term + "⟩"

    result = PAGE.sub(pack, original)
    require(0 < len(keys) == original.count("End.expand "), "page format changed")
    require(PACKED.sub(lambda m: hex(decode(m[1])[2]), result) == original, "source drift")
    if audit:
        opts = "set_option Elab.async false\nset_option maxRecDepth 12000\n"
        return HELPER + f"Audit{i}", IMPORT + opts + "\n".join(checks) + "\n"
    return BASE + str(i), IMPORT + result


def overlay(indices=range(6), audit: bool = False) -> dict[str, str]:
    helper = (ROOT / f"{HELPER}.lean").read_text(encoding="utf8")
    return {HELPER: helper, **dict(generate(i, audit) for i in indices)}

if __name__ == "__main__":
    from Uniform2754ChainFootprintBatch import emit
    emit(__doc__, 6, overlay)
