"""Check the extra degree from each selected later slot."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import invoice, code


def path_zero(q, i, r):
    if r <= 0:
        return True
    for v in (510, 254, 126, 62, 30, 14, 6, 2):
        action = code(q, 4+i, v, r)
        if action != 2:
            return action != 1
    return False


def main():
    intervals = positions = 0
    for q in range(6, 20):
        for i in (1, 2, 3):
            top = invoice(q, 29+i, q)
            step = 2 << i
            bottom = top - min(q, 8)*step
            assert 0 < bottom <= top <= 512
            for r in range(bottom, top+1, 2):
                assert not path_zero(q, i, r)
                positions += 1
            intervals += 1
    print(intervals, positions)


if __name__ == "__main__":
    main()
