"""Reconstruct the pin weight tables before comparing with the main literals."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
SOURCE = "40cd89386e59aa70d23e19c62ac559085feb5e32"


def bounds(h, r, i):
    d = 1 << (h - i - 1)
    x = (r + d) // (2 * d)
    return max(0, (2*x - 1)*d), min(1 << h, (2*x + 1)*d)


def check(h, packed):
    size = 1 << h
    denom = 1 << 20
    if packed >> (24 * h * size):
        raise ValueError(f"high bits at height {h}")

    def mass(table, left, row):
        total = 0
        for i in range(h):
            lo, hi = bounds(h, row, i)
            if left < lo <= row < hi:
                total += (table >> (24 * (h * row + i))) & 0xffffff
        return total

    if mass(packed, -1, 0) > 4 * 280000:
        raise ValueError(f"initial bound at height {h}")
    generated = 0
    for row in reversed(range(size)):
        for i in range(h):
            _, end = bounds(h, row, i)
            if not row < end <= size:
                raise ValueError((h, row, i, end))
            value = denom if end == size else (mass(generated, row, end) + 3) // 4
            if not 0 <= value < 1 << 24:
                raise ValueError((h, row, i, value))
            generated += value << (24 * (h * row + i))
    if generated != packed:
        raise ValueError(f"packed value differs at height {h}")
    return h * size


text = subprocess.check_output(["git", "show", f"{SOURCE}:src/Alias29PinWeightData.lean"],
                               cwd=ROOT, text=True)
entries = 0
for h in range(1, 9):
    literal, = re.findall(rf"^def weights{h} : ℕ := (0x[0-9A-Fa-f]+)$", text, re.MULTILINE)
    entries += check(h, int(literal, 16))
print("matching literals", 8, "fields", entries)
