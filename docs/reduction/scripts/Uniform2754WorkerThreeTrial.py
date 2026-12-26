"""Item 14 at K = 5713. Exact conditional arithmetic, with optional Lean row checks."""

import argparse
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeReceiptSum as receipt

U = 10**6
G = 2**127
C = Q(2**59 + 131, 131 * 2**52)
Z = 2**18 * 4992 * 2160
ZW = Z - (36 * 614407 + 512 * 36 * 145 + 512 * 4992 * 6 * 12 + 2**18 * 4992 * 6 * 5)
NMAX = 2**40 + 71761947897
S = Q(5713, 4002)
CUT = S * Q(78, 100)
ROWS = "GHIJKLMNO"
RATES = (1000, 1011, 1035, 1093, 1222, 1464, 1884, 2425, 3114)
OFFSETS = (953, 950, 956, 973, 944, None, None, None, None)
FIRE = (100, 100, 100, 100, 100, 100, 118, 194, 346)
# Windows93.lo, Windows93.cap. The tight rows only replace excess.
WINDOWS = (
    (761376, 1024),
    (2030738984965797987745792, 611382492),
    (1511677975592091435192798707978338304, 2056437386),
    (5087714488481062567801685307207712768, 5333738689),
    (13199888099348824952698892799547801600, 12148001999),
    (30068153070658544854658775960940183552, 23265933138),
    (57591457513974214779578659706083737600, 39128479546),
    (96861166418395742211015494077505339392, 55336026449),
    (136986659852075111727360397556559380480, 71761947897),
)


def acceptance(k):
    return Q(Z * 2**52 * 255**15 * (2**62 // 255**6) * k, 2**256)


def check_source(path):
    def read(stem):
        return (path / (stem + ".lean")).read_text(encoding="utf-8")

    rates = re.findall(
        r"\(tight([G-O]),([0-9/]+)\)", read("AllRows").split("theorem coverage")[0]
    )
    assert rates == [
        (i, str(Q(a, 1000))) if a == 1000 else (i, f"{a}/1000")
        for i, a in zip(ROWS, RATES, strict=True)
    ]
    caps = read("Windows93")
    tight = read("Tight")
    data = read("Second")
    offsets = read("Uniform2752FinalPFundedOffPoint")
    for i, (lo, cap), d, fire in zip(ROWS, WINDOWS, OFFSETS, FIRE, strict=True):
        assert re.search(rf"def {i} : Row := ⟨{lo},\d+,{cap},", caps)
        assert f"def tight{i} : Row := {{ {i} with excess :=" in tight
        record = data.split(f"abbrev data{i} : Data where", 1)[1].split("theorem", 1)[0]
        assert int(re.search(r"cap := (\d+)", record)[1]) == cap
        assert int(re.search(r"fireNum := (\d+)", record)[1]) == fire
        lit = re.search(rf"theorem Dpt_{i} : Dpt tight{i} = (\S+) :=", offsets)[1]
        assert lit == "cutoff5713" if d is None else Q(lit) == Q(d, 1000)
    assert "ValidAtOff point2752 Dpt Fpt36 19573 21150 1150 40000" in read(
        "Uniform2752FinalPFundedOffPoint36"
    )
    assert "def Fpt36 (_ : Row) : ℚ := 36/100" in read(
        "Uniform2752FinalPFundedOffPoint36"
    )
    assert "def tilt := (1:ℚ)/8192" in read("Alias29ExternalWideLoss")
    assert "def tries := prob P h t (2^26) (f.top,∅) 26" in read(
        "Uniform2752FinalPScan"
    )
    assert "theorem perRequest25 : loss (2^25) 26 ≤ 1/2^389" in read("RetryBudget25")
    assert "x.suffix.card ≤ 12 ∧ x.top.card ≤ 5" in read("MomentKeyMass")
    assert "def sample := tapeSample (2^26)" in read("Alias29External")
    assert "def ratio : ℚ := Z / (Second.Zw : ℚ)" in read("WeakTilt")
    print("Source rows, offsets, fire charges and retry literals agree")


def prices():
    # The allowances case of ReceiptSum. Inputs still require physical bounds.
    ell = Q("1069.202906") + Q("0.123") + receipt.INTERIOR + 1144 + Q("9.199")
    m1 = receipt.REL * receipt.PAIRED + S * ell
    excess, mean = receipt.EXCESS + m1, receipt.MEAN + m1
    high = receipt.high(109, 168)
    assert receipt.S == S and receipt.REL == Q(5713, 4379)
    assert excess <= 18903 and receipt.RESERVE <= 1
    assert excess + receipt.RESERVE <= 18910 and high <= 1090 <= 1150
    assert mean <= 40000 and mean / S <= 40000
    assert high / S <= 3200 and 18910 + 1150 <= 22400
    assert Q(97, 100) <= C <= Q(98, 100)
    assert Q(111, 100) <= CUT <= Q(112, 100) and C <= 2 * CUT
    pair = (1 + Q(1, U)) * 40000**2 / (2 * C * U)
    assert pair <= 820 and 1150 + 820 <= 3200
    assert 18910 + 1150 + 820 <= 22451
    print("Excess, mean, header, high, pairs at mean 40000 (upper, microG)")
    print(*(receipt.upper(x) for x in (excess, mean, receipt.RESERVE, high, pair)))


def short_weak():
    assert 29 * 197 == 5713 and 5713 * 75723 == 432605499 <= 12896 * 33546
    assert Z == 2826625351680 and ZW == 2787157849860
    a0, a = acceptance(4379), acceptance(5713)
    assert a == S * acceptance(4002) == Q(5713, 4379) * a0
    hd = 380688 * a
    short = C + (6 + 16) * 9 * 16 / (2 * a0 * (2**40 + 1024)) + Q(G, 2**344)
    tail = Q(36 * NMAX, ZW) ** 94 / factorial(94)
    smaller = Q(Z, ZW) ** 94 / 2 + a * G * tail
    weak = C + smaller
    assert hd <= 6 and short <= Q(99, 100)
    assert smaller <= 2 and weak <= Q(28688, 10000)
    assert Q(28688, 10000) + Q(1, 10) <= Q(99, 100) * Q(2999, 1000)
    early = 16 * 9 * 17 * 2 / (a0 * NMAX) + Q(G, 2**344)
    assert early <= Q(1, 10)
    print("hd, S, W, EndSmaller, small early (upper, in the note's units)")
    print(*(receipt.upper(x) for x in (hd, short, weak, smaller, early)))
    # RetryBudget25.block2048 uses Bernoulli to avoid a gigantic exact power.
    x = Q(1, 120000)
    assert x <= a0 * Q(ZW, Z)
    assert Q((614407 + 512 * 145) * 36 + 12 * 512 * 4992 * 6, Z) <= Q(ZW, Z * 8192)
    assert (1 - x) * (1 + x) <= 1 and 1 + 2048 * x == Q(1907, 1875)
    assert Q(1875, 1907) ** 64 <= Q(11, 32)
    assert 2048 * 64 * 256 == 2**25
    assert Q(11, 32) ** 256 + Q(1, 32768) ** 26 <= Q(1, 2**389)
    assert 21 + 5 == 26 and Q(1, 2**389) + Q(1, 8192) ** 21 <= Q(1, 2**272)
    assert Q(2**41, 2**272) <= Q(99, 100 * G * 1000)
    print("Retry fuel", 2**25, "slots", 26, "weak loss per request <= 2^-272")


def windows():
    a0, a = acceptance(4379), acceptance(5713)
    print(
        "Row, trial upper, funded budget lower, headroom lower, raw headroom lower (microG)"
    )
    for i, t, (lo, cap), d, fire in zip(
        ROWS, RATES, WINDOWS, OFFSETS, FIRE, strict=True
    ):
        r = Q(t, 1000)
        assert 1 <= r <= Q(3114, 1000)
        assert 2**40 + cap <= NMAX
        assert Q(G, 2**367) + 4 * cap / a0 <= Q(max(lo, 2**48), 10)
        raw = r * 40000 + 1 + r * r * 3200
        assert raw <= 160000
        raw_room = U * acceptance(4002) / (4 * a) - raw - fire
        assert raw_room >= 0
        d = CUT if d is None else Q(d, 1000)
        assert 0 < d <= CUT
        m = max(C - CUT, r * 40000 / U)
        shift = (m * m / U + (m - C + d) ** 2) / (4 * d)
        extra = Q(36, 100) * (CUT / d - 1) * r * 19573
        pool = 21150 * r + 1150 * (r * r - r)
        available = pool + U * shift + extra + fire
        needed = r * 18910 + r * r * 1970
        assert needed <= available
        # Coarser proof that uses no positive contribution from fire or extra.
        if i <= "K":
            assert 820 * r <= 1090
            assert needed <= pool
        else:
            assert d == CUT and m - C + d >= Q(17, 100)
            assert U * shift >= 6450 and needed - pool <= 4558
        print(
            i,
            receipt.upper(needed),
            available // 1,
            (available - needed) // 1,
            raw_room // 1,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--src", type=Path, help="directory of the cited Lean sources")
    args = parser.parse_args()
    if args.src:
        check_source(args.src)
    prices()
    short_weak()
    windows()
