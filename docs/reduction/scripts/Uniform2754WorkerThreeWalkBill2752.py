"""Convert the 69 refined Walk upper numerators to width bills.

By default check only the integer conversions. With --load or --all,
also regenerate the inputs and replay the C++ numerator calculation.
"""

import argparse
from hashlib import sha256
from math import ceil
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeHighWalk as source
from Uniform2754WorkerThreeSixInputs import WIDTHS, deck, weight
from Uniform2754WorkerThreeSixPrefix import D


# Each pair represents m * 2^e in the common denominator D * deck(u, 1, q).
# One row per load, in WIDTHS order. These are replay outputs.
UPPER = {
    6: ((14237231512141344439, 1678), (15252206965000572647, 1701), (12580924730040840475, 1724)),
    7: ((13547321229927283147, 1885), (16219467332188382293, 1912), (14030301367571765915, 1939)),
    8: ((10380519015209755869, 2092), (13945119565957683821, 2123), (12695390689595578050, 2154)),
    9: ((13688382471251869189, 2298), (10346587706808885079, 2334), (9937321490088630878, 2369)),
    10: ((15894423293510446772, 2504), (13549948639367289618, 2544), (13754863199533929578, 2583)),
    11: ((17126881709604072835, 2710), (16494979980313466967, 2754), (17721169462871889001, 2797)),
    12: ((17738016588134613424, 2916), (9661100848310829688, 2965), (10993954681189163086, 3012)),
    13: ((17099102357599968271, 3122), (10549011104308139275, 3175), (12730357096137080818, 3226)),
    14: ((16190927631808979290, 3328), (11327894428066910282, 3385), (14510737073257708950, 3440)),
    15: ((14164060096091360748, 3534), (11247805430075548026, 3595), (15303460486649437635, 3654)),
    16: ((11850575619964227018, 3740), (10687335686983325521, 3805), (15450552280405359603, 3868)),
    17: ((9666666697021198067, 3946), (9906761928962006669, 4015), (15225138899066182656, 4082)),
    18: ((16199070234480745554, 4151), (9440530258936137281, 4225), (15433334392704617726, 4296)),
    19: ((13396551841650728025, 4357), (17760845156862981706, 4434), (15443495684445494249, 4510)),
    20: ((11301143829304640131, 4563), (17054916544899025172, 4644), (15784887052354938960, 4724)),
    21: ((9733260120195350634, 4769), (16715746629560961748, 4854), (16462944158837132212, 4938)),
    22: ((16255879837915652404, 4974), (15913072285667694585, 5064), (16702819204983029892, 5152)),
    23: ((12733665414156146707, 5180), (14202809052071291461, 5274), (15882022493602442778, 5366)),
    24: ((11041463074166391510, 5386), (14031927516892918907, 5484), (16718592888963297950, 5580)),
    25: ((9744451580822257926, 5592), (14125166553598173646, 5694), (17962978145627394816, 5794)),
    26: ((14476180707499302871, 5797), (11978870661368542149, 5904), (16312100073210501555, 6008)),
    27: ((16532774990352888991, 6003), (15591923172593528432, 6114), (11367258098615583331, 6223)),
    28: ((12776303249183470127, 6209), (13769153652358074720, 6324), (10806893942140833451, 6437)),
}
PAID = (350957700, 54626071, 976935797)
UNIT = 10**9


def width_price(q, u, pair):
    m, e = pair
    assert 1 << 63 <= m < 1 << 64 and 0 <= e < 8192
    w = weight(u, q)
    den = D * deck(u, 1, q)
    price = UNIT * w * (m << e) / den
    bill = ceil(price)
    lhs = UNIT * w.numerator * (m << e)
    rhs = den * w.denominator
    assert 0 < lhs and (bill - 1) * rhs < lhs <= bill * rhs
    return price


def regenerate(q, exe):
    with tempfile.TemporaryFile(mode="w+", encoding="ascii") as f:
        source.output(q, f)
        f.seek(0)
        run = subprocess.run([exe], stdin=f, stdout=subprocess.PIPE, text=True, check=True)
    observed = tuple(tuple(map(int, row.split())) for row in run.stdout.splitlines())
    assert observed == UPPER[q], (q, observed, UPPER[q])


def replay(loads):
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "walk-bill"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        cpp = Path(__file__).resolve().with_suffix(".cpp")
        subprocess.run(compiler + ["-O3", "-std=c++20", cpp, "-o", exe], check=True)
        for q in loads:
            regenerate(q, exe)
            print("replayed", q, flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay")
    parser = argparse.ArgumentParser(description=__doc__)
    choose = parser.add_mutually_exclusive_group()
    choose.add_argument("--load", type=int, choices=range(6, 29), help="recompute one load")
    choose.add_argument("--all", action="store_true", help="recompute every load")
    args = parser.parse_args()
    assert tuple(UPPER) == tuple(range(6, 29)) and WIDTHS == (16, 32, 64)
    assert D == 1 << 192
    loads = [args.load] if args.load else list(UPPER)
    if args.load or args.all:
        replay(loads)
    else:
        print("conversion only")
    total = joined = 0
    digest = sha256()
    for q in loads:
        values = [width_price(q, u, pair) for u, pair in zip(WIDTHS, UPPER[q], strict=True)]
        bills = list(map(ceil, values))
        row = sum(bills)
        pooled = ceil(sum(values))
        assert pooled <= row <= pooled + 2
        line = " ".join(map(str, [q, *bills, row, pooled]))
        print(line)
        digest.update((line + "\n").encode("ascii"))
        total += row
        joined += pooled
    if not args.load:
        assert total == 113464697411 and joined == 113464697387
        print("rows sha256", digest.hexdigest())
        print("widths", total, "joined", joined)
        print("paid", sum(PAID), "total with width ceilings", sum(PAID) + total)


if __name__ == "__main__":
    main()
