"""Source values for the terminal replays. All weights below are in micro-units."""
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from pathlib import Path
import re

from Uniform2754WorkerThreeDeep import data

SRC = Path(__file__).resolve().parents[3] / "src"
J = "Uniform2754ChainRadiusProofJointShift"
S = J + "LightSix"
T = "Uniform2754ChainWarmProofTrace"
WIDTHS = (16, 32, 64)
G = 10**6 * 2**320

HASHES = {
    J + "ReplayQ16": "83117fe0bed271f0fcf2666bfefa638ecd47588c349509409262500d5cc5636e",
    J + "ReplayQ17": "e57a042a9c0faa3fbec6e1128f6ac5073d47d3bf0f9cf4e36dd52e30ca6b17aa",
    J + "ReplayQ18": "2de51ed09a64ffdabeb77174b62d3c0c5493267e5bdaa7e1a6da03e83ccdf04a",
    J + "ReplayQ19": "0bbe14757667ebcd2e166bc49a3286bfd523a4f0c034962271ec9f3962d4c9fb",
    J
    + "LightSmallUse3to5": "b33cb2721ef5f4ade511270e6f8b631c834c72ea8206fb2286f29d2c899efa22",
    J + "ReplayQ8": "3f0c8758785538db5f71b4e47924fa22205413f961238ba69ef7bf203f3d0d49",
    J
    + "ReplayQ9To15": "86c19f30c66d44dad3eb24c316f96bec3b83b470f86576e00db1262eeddf4f0e",
    S + "Seed": "7e442fd6f2d0e77ea67aa8df7b1bf2b3c2030e7c85fa94d4eb4544992b3fafe5",
    S + "Share": "9bdf03f9e353c868fabc39ef4327edd640c5f0e64f2a8df02c4b35f8245dca21",
    S + "Rec16A": "9e7d3f732a501434d733d6f4f8ced2eb9e08a19ed06f8b7d0fd072e48048932b",
    S + "Ceilings": "5011c2ddfe1ffec806bd67e938a21092b694f68be6b68061dde132e5248cdccb",
    S + "Mass": "c0661147bd1293718420dd54bfa92809b6aad271e7aba4f2ff3825301e78ae91",
    J
    + "LightSmall6": "ca846f0c3dcb2264a52b5c9bbbea8751cb8224c34c0dd1ce08af3aac5e50c248",
    J
    + "LightSmallUse6to7": "3a3e6dfefcc338763ece756be9f5b7f5b6f8d2c387706fa35eccdac85e4a2fe1",
    T + "Light": "05e613ce9a12cf0839025b53126bccb095d0671f7c9df99de37cf26b7a0c4601",
}


@cache
def read(stem):
    raw = (SRC / (stem + ".lean")).read_bytes()
    assert sha256(raw).hexdigest() == HASHES[stem], stem
    return raw.decode("utf8")


@cache
def weight(u, q):
    k = {16: 0, 32: 1, 64: 2}[u]
    z1, z3 = 5 * 960 + 6 * 32, 5 * 312 + 6 * 100
    zm = 2**18 * z1 * z3 - (36 * 614407 + 512 * 36 * 82 + 512 * z1 * 6 * 2)
    scale = Q(2**81 * 39 * 135 * 255**15 * (2**62 // 255**6) * 4002, 2**129)
    pos = (960 * 312, 960 * 100 + 32 * 312, 32 * 100)[k]
    cap = scale * Q((745, 820, 828)[k], 29 * zm)
    pool = list(
        map(
            int,
            re.search(r"if k = %d then \[([0-9, ]+)\]" % k, data("Alias29Pooled.lean"))[
                1
            ].split(","),
        )
    )
    return Q(pos * 2**18 * pool[q] * 10**6, 2**200) * cap


def row_unit(q):
    return 4096**q * 8 * 23120 ** (q + 1) * G


def entry(x, h, k):
    z = (x >> (48 * (2 * k + h))) % (2**48)
    return (z % (2**35)) << (z >> 35)


@cache
def bank(u):
    seed = int(re.search("readCount (0x[0-9a-f]+)", read(S + "Seed"))[1], 16)
    recs = re.findall(
        r"=> readCount (0x[0-9a-f]+)", read(S + ("Rec16A" if u == 16 else "Share"))
    )
    assert len(recs) == (6 if u == 16 else 12), len(recs)
    j = 6 if u == 64 else 0
    return [seed] + [int(r, 16) for r in recs[j : j + 6]]


def first_totals(u):
    f = read(S + "Mass").split("def first" + str(u) + " :")[1].split("theorem")[0]
    v = [int(x) for x in re.findall(r"\| [0-6] => (\d+)", f)]
    assert len(v) == 7
    return v


def scale(u, b):
    if b <= 2:
        return 4096 * (u - 1), 0 if b == 0 else u
    if b == 3:
        return 8192 * (u - 1), 2 * u - 1
    if b == 4:
        return 131072 * (u - 1), 32 * u - 31
    return 4096, 1


def deck(u, b, q=6):
    """deckUnit gridUnit i q b, including the advance at b when b<7."""
    v = row_unit(q)
    for step in range(6, b - 1, -1):
        den, _ = scale(u, step)
        radix = 255 if step < 2 else 1445
        v *= den**q * 8 * (16 * radix) ** (q + 1)
    return v
