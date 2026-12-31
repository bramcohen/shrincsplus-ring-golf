"""Check the finite geometry and cover inputs of BandCover2752."""

import sys
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlyWave as wave
import Uniform2754WorkerThreeEarlySieve as sieve
from Uniform2754WorkerThreeInteriorCheck import geometry


def coverage():
    for q in range(4, 29):
        K = wave.known(q)
        assert K[46] == q
        for h, cap in enumerate(sieve.caps(q), 2):
            assert cap == max(K[j+10+h] for j in range(28)) + q * (2**h - 1)
        for t, required in enumerate(wave.coverage(q)):
            s = t + 10
            bound = min((K[s+i] + q * (2**i - 1)) // 2**i
                        for i in range(min(3, 46-s) + 1))
            assert required == 256 - min(bound, 256) - 2 * (t == 35)
            assert required > 0


def triples():
    found = set()
    for left, mid, right in combinations(sieve.sites(), 3):
        if left[0] or right[1] != 128 or left[1] < mid[0] or mid[1] < right[0]:
            continue
        if left[1] >= right[0] or left[2] == right[2] == 0:
            continue
        if mid[0] == 0 or mid[1] == 128:
            continue
        assert mid[2:] == (1, 1)
        found.add((left[2], right[2]))
    assert found == {(0, 1), (1, 0), (1, 1)}


def terminal():
    # Directly advance from a target at 0 at date 35. The nine bits
    # through turn 43 suffice, including for the positions at date 45.
    guard = {i % 2049 for i in (0, 512, -512, 513, -513, 1024, -1024)}
    for word in range(512):
        w = 0
        roots = {}
        for t in range(35, 44):
            b = (word >> (43-t)) & 1
            roots[t] = (4*w + 3*(1-b), 1-b)
            w = 2*w + b
        other = (w + 1024 + (-1 if b else 2)) % 2049
        frozen = {(w+i) % 2049 for i in guard | {1, 2048}} | {other}
        assert len(frozen) == 10
        for s in (44, 45):
            used = set()
            for t, (root, far) in roots.items():
                i = s - t - 2
                if not 0 <= i <= 7:
                    continue
                for x in range(2**i + 1):
                    if t == 35 and s == 44 and x in (0, 128):
                        continue
                    if t == 43 and x != far:
                        continue
                    site = (2**i * root + 1024 + x) % 2049
                    assert site not in used
                    used.add(site)
                    if s == 44:
                        assert site not in frozen
                    else:
                        for bit in (0, 1):
                            assert (1025 * (site - bit)) % 2049 not in frozen


if __name__ == "__main__":
    coverage()
    triples()
    assert geometry() == 15360
    terminal()
    print("25 loads, 3 triples, 15360 center/exit checks, 512 terminal words passed")
