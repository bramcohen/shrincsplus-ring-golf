"""Check secondary heights and short-run limits using the ordinary gap digits."""
import re
from pathlib import Path

source = Path(__file__).resolve().parents[1] / 'src/Uniform2754OrdinaryGapLimits.lean'
digits = {int(q): int(x) for q, x in re.findall(r'def gaps(\d+) : ℕ := (\d+)', source.read_text() + source.with_name('Alias29WaveGaps.lean').read_text())}


def gap(q, t):
    return 0 if t == 46 else (digits[q] >> (11*(45-t))) % 2048


count = short = peak = 0
for q in range(4, 29):
    for t in range(1, 36):
        for length in range(1, gap(q, t+11)+1):
            height = min(35-t, 10-(length-1).bit_length())
            end = t+11+height
            width = length << height
            assert 0 <= height and end <= 46 and width <= 1024
            count += 1
            if length <= 8:
                limit = gap(q, end)
                assert 2*limit < width, (q, t, length, height, end, limit)
                assert 4*limit < width
                for i in range(height):
                    unit = 1 << (height-i-1)
                    for x in range((length << i)+1):
                        left = max(0, (2*x-1)*unit)
                        right = min(width, (2*x+1)*unit)
                        assert 2*(right-left) <= width
                        assert left > limit or right+limit < width
                peak = max(peak, limit)
                short += 1
                for h in range(height+1):
                    scale = 1 << (height-h)
                    assert (limit//scale)*scale <= limit < (limit//scale+1)*scale
print(count, "runs,", short, "short runs, maximum short limit", peak)

for height in range(1, 11):
    for h in range(1, height+1):
        scale = 1 << (height-h)
        for length in range(1, min(8, 1024 >> height)+1):
            for i in range(h):
                for x in range((length << i)+1):
                    def ends(j):
                        unit = 1 << (j-i-1)
                        return max(0, (2*x-1)*unit), min(length << j, (2*x+1)*unit)

                    assert ends(height) == tuple(scale*y for y in ends(h))
            for g in range(37):
                for r in range((length << h)+1):
                    assert ((length << height) - g <= r*scale) == ((length << h) - g//scale <= r)
