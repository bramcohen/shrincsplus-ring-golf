"""Exact block-seven peak replay at zero late entrants."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeRetainSat2752 as S


def peak_rows():
    def projected(phase):
        data = S.six.book(16, 7, phase)
        return [[(f, c, a) for f, c, a, _ in lane] for lane in data]
    books = [projected(i) for i in (0, 2)]
    # Powers are read in the same 560-bit survivor radix as triples.
    X = 1 << 560
    for c in range(29):
        for n in range(min(c, 25)+1):
            totals = [[sum(f*center**(c-n)*a**n for f, center, a in lane)
                       for lane in book] for book in books]
            den = 1445*(16*1445)**c << (12*n)
            for j in range(c+1):
                low, high = [[z % X for z in panel] for panel in totals]
                for panel in (low, high):
                    for bit in (1, 2, 4, 8):
                        for m in range(16):
                            if not m & bit:
                                panel[m] -= panel[m | bit]
                out = [0]
                for m in range(1, 16):
                    assert high[m] >= low[m] >= 0
                    a = S.up(low[m] << (32+8*n), den)
                    b = S.up((high[m]-low[m]) << (32+8*n), 2*den) if j < c else 0
                    out.append(a+b)
                yield (c, n, j), out
                totals = [[z >> 560 for z in panel] for panel in totals]
            assert not any(map(any, totals))


def verify(reference):
    digest = sha256()
    count = 0
    for key, row in peak_rows():
        assert reference[key] == row
        digest.update((" ".join(map(str, (*key, *row)))+"\n").encode("ascii"))
        count += 1
    assert count == len(reference)
    print(count, digest.hexdigest())


if __name__ == "__main__":
    verify(S.books()[3])
