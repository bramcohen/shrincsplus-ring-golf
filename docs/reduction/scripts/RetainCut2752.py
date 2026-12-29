"""Check all bit-eligible low front panels at both remaining degrees."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuRows import front


def panels():
    for b in (0, 1):
        for d in range(4):
            for m in range(16):
                if not m >> d & 1:
                    continue
                for inc in (0, 1):
                    r = (2 * (m % (1 << d)) + inc).bit_count()
                    for big in (False, True):
                        yield b, d, m, r, big


if __name__ == "__main__":
    rows = list(panels())
    assert len(rows) == len(set(rows)) == 256
    for b, d, m, r, big in rows:
        a = front(6, d, 6-b, r, m, big)
        assert all(n >= 2 or z == 0 for (n, _, _), z in a.items())
    print(len(rows), "panels")
