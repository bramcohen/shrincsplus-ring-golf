"""Test the analytic fresh word with a uniform tail in the oldest age."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeSixInputs import scale


def positions(q):
    dense = unused = saved = 0
    for k in range(q + 1):
        for x in range(q - k + 1):
            for y in range(q - k - x + 1):
                tags = (1 + min(x, 1)) * (1 + min(y, 1))
                n = q - k - x - y
                dense += tags * 6 * 2 * (n + 1)
                unused += tags * 6
                saved += tags * 2 * n * (1 + 5 * (k + x > 9))
    return dense, dense - unused - saved


def test(u, b, q):
    den, num = scale(u, b)
    unit = 2 * (den // 4096)
    # Vary the digit width and test a short and a long tail.
    for n in (0, 1, 4, q):
        bits = 198 + 14 * n
        e = 1 << bits
        h = 1 << (bits * (q + 1))
        a = 1 + unit * (e + h)
        f = 1 + num * (e + h)
        assert a > f
        c = (a + 1 + unit * (2 * e + h)) * ((1 << 192) - 1)
        first = (1 << 191) + 17
        v = first
        for j in range(n):
            v = f * v + a**j * c
        assert v == first * f**n + c * ((a**n - f**n) // (a - f))


if __name__ == "__main__":
    for q in (6, 10, 16, 20, 28):
        print(q, *positions(q))
        for u in (16, 32, 64):
            for b in range(1, 7):
                test(u, b, q)
