"""Compare the slot fields with WarmMenuFields2752 and check both root schedules."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainFrontBridge2752 import first, early
from RetainRearBridge2752 import fields


def warm(s, far):
    top = 8 if s < 10 else 7
    loss = 1 << (9-top)
    lo, hi = (512, 768) if far else (0, 512)
    t = 25+s
    result = {}
    for j in range(top+1):
        h = 512 >> j
        n = (1 << j if j else 0) if s < 4 else (1 << j)//2 + 1
        counts = {}
        for x in range(n):
            v = min(hi, (2*x+1)*h) - max(lo, (2*x-1)*h) - loss
            if v > 0:
                counts[v] = counts.get(v, 0)+1
        for v, count in counts.items():
            edge = v == h-loss
            a = count << 10
            b = ((1 << j)*(2 if edge and not far else 1) if s < 4
                 else 1 << (10+j-min(44-t, 9 if edge else 10)))
            age = t+j-29
            w = 1 << (11-max(9, age-3)) if t > 32 and age >= 9 else 0
            old = result.get(v, (0, 0, 0, 0))
            result[v] = tuple(x+y for x, y in zip(old, (a, b, a*w, b*w)))
    return result


def run():
    comparisons = reads = 0
    for s in range(12):
        for far in ([False, True] if s < 4 else [False]):
            original = warm(s, far)
            data = first(far) if s < 4 else early() if s < 8 else fields(s-8, 2)
            assert original == data
            assert sorted(data, reverse=True) == ([254,126,62,30,14,6,2] if s < 4 else
                [510,254,126,62,30,14,6,2] if s < 10 else [508,252,124,60,28,12,4])
            top = 8 if s < 10 else 7
            reads += len(data)*sum((1 << j if j else 0) if s < 4 else (1 << j)//2+1 for j in range(top+1))
            comparisons += len(data)
    for m in range(16):
        ds = [i for i in range(4) if (m >> i) & 1]
        for d in range(4):
            assert [4+i for i in ds if d < i] == [
                j for j in (5, 6, 7) if d+4 < j and (m >> (j-4)) & 1]
        assert (len(ds) == 1 and ds[0] >= 2) == (m in (4, 8))
    print(comparisons, "positive fields,", reads, "literal width positions, 64 suffixes, 16 rear masks")


if __name__ == "__main__":
    run()
