"""Additional date prices for FirstWindow. Run from the repository root."""
import hashlib
import subprocess
import sys
import tempfile
from fractions import Fraction
from math import ceil
from pathlib import Path

OLD = "1a72f82bd73ed78793bd58ca454b82a85abbea00"
DATES = range(28, 32)


def prepare(root):
    (root / "src").mkdir()
    for name in ("Alphabet", "WaveNumbers", "Pooled"):
        path = f"src/Alias29{name}.lean"
        (root / path).write_bytes(subprocess.check_output(["git", "show", OLD + ":" + path]))
    dest = root / "docs/reduction/scripts"
    dest.mkdir(parents=True)
    for p in Path(__file__).resolve().parent.glob("Uniform2754WorkerThree*.py"):
        source = p.read_text()
        if p.name == "Uniform2754WorkerThreeInteriorPrices.py":
            for before, after in (
                ("1 <= j <= 27", "28 <= j <= 31"),
                ("v += 2 * e", "v += 2 * e + (0 if triple else 3)"),
            ):
                assert source.count(before) == 1
                source = source.replace(before, after)
        (dest / p.name).write_text(source)
    sys.path.insert(0, str(dest))


def run(loads):
    import Uniform2754WorkerThreeInterior as I
    import Uniform2754WorkerThreeEarlyWave as wave

    def caps(q):
        K = wave.known(q)
        return tuple(
            max((K[j+10+r] + q*(2**r-1))*2**(h-r)
                for j in DATES for r in [min(36-j, h)])
            for h in range(2, 7)
        )

    from functools import cache
    I.S.caps = cache(caps)
    assert len(set(loads)) == len(loads) and set(loads) <= set(range(4, 29))
    digest = hashlib.sha256()
    total = 0
    for q in sorted(loads):
        for u in (16, 32, 64):
            value = sum(I.bracket(u, q, j, t, e, prev)
                        for e, prev in zip(I.W.EXITS, (0,) + I.W.EXITS)
                        for t in (True, False) for j in DATES)
            ticks = ceil(I.weights()[u, q] * Fraction(value, u**q * I.W.ROUND))
            line = f"{q} {u} {ticks}\n"
            print(line, end="", flush=True)
            digest.update(line.encode())
            total += ticks
    print("Rows", 3 * len(loads), "ticks", total, "digest", digest.hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with tempfile.TemporaryDirectory() as tmp:
        prepare(Path(tmp))
        run(list(map(int, sys.argv[1:])) or list(range(4, 29)))
