"""Compare 590-bit limb replay to scalar rank rows and contiguous packing."""
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRankDot2752 import packed


def limbs(v, rows):
    count = max(1, (sum(v).bit_length() + 589) // 590)
    rank = [sum(x << (1363 * s) for s, x in enumerate(column)) for column in zip(*rows)]
    outputs = [0] * len(rows)
    for i in range(count):
        digit = [(x >> (590 * i)) % (1 << 590) for x in v]
        assert max(map(sum, rows)) * max(digit) < (1 << 1363)
        word = sum(x * y for x, y in zip(rank, digit))
        for s in range(len(rows)):
            outputs[s] += ((word >> (1363 * s)) % (1 << 1363)) << (590 * i)
    return outputs, count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rand = Random(2752)
    for n, c, width in [(0, 0, 0), (1, 6, 1181), (5, 14, 2904), (12, 28, 6250), (28, 28, 6250)]:
        v = [rand.getrandbits(width) for _ in range(n + 1)]
        rows = [[rand.getrandbits(512) for _ in v] for _ in range(c + 1)]
        result, count = limbs(v, rows)
        assert result == [sum(x*y for x, y in zip(v, row)) for row in rows]
        assert result == packed(v, rows)
        print(n, c, width, count, (n + 1) * (c + 1), (n + 1) * count, (c + 1) * count)
