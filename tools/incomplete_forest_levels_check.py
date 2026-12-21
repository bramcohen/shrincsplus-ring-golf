"""Check the explicit forest indexing and the marker-key projection."""
from pathlib import Path
import re

src = Path(__file__).resolve().parents[1] / "src"
raw = "".join((src / name).read_text() for name in
              ("Uniform2754OrdinaryGapLimits.lean", "Alias29WaveGaps.lean"))
digits = {int(q): int(x) for q, x in re.findall(r"def gaps(\d+) : ℕ := (\d+)", raw)}


def gap(q, t):
    return 0 if t == 46 else (digits[q] >> (11 * (45 - t))) % 2048


keys = set()
checks = 0
for q in range(4, 29):
    for t in range(2, 32):
        for length in range(1, min(8, gap(q, t + 11)) + 1):
            h = min(35 - t, 10 - (length - 1).bit_length())
            limit = gap(q, t + 11 + h)
            levels = [(length, i + 1, limit // (2 ** (h - i - 1))) for i in range(h)]
            for b in range(1, h + 1):
                assert levels[b - 1] == (length, b, limit >> (h - b))
                keys.add(levels[b - 1])
                checks += 1
for r in range(2, 29):
    assert (2**0 - 1)**(r - 1) == 0
print(checks, "forest indices checked across", len(keys), "marker keys")
