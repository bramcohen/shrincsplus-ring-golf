"""Check the packed loop words and the arithmetic of the HT-only lower bound."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from re import findall
from struct import unpack

src = Path(__file__).resolve().parents[3] / "src" / "SignLogImage2752.lean"
raw = src.read_text().split("def code :", 1)[1].split("def image :", 1)[0]
code = b"".join(int(x, 16).to_bytes(4 * int(k), "little")
                for k, xs in findall(r"blocks 32 (\d+) \[([^]]+)\]", raw)
                for x in findall(r"0x[0-9a-fA-F]+", xs))
assert sha256(code).hexdigest() == "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5"
ops = unpack("<8006I", code)


def check(pc, expected):
    start = (pc - 0x1000) // 4
    assert ops[start:start + len(expected)] == expected


total = 0
for row, b, cap, n, s, partner, twin in [
    ("HT2", 90, 10988, 1328199, 10927, 0x4FC8, 0x51A4),
    ("HT1", 78, 9270, 1090041, 9216, 0x44C4, 0x46A0),
    ("HT0", 124, 11800, 1100000, 11673, 0x39F0, 0x3B8C),
]:
    check(partner, (0x03687863, 0x01886B83, 0x02080813, 0xFF7A9AE3))
    check(twin, (0x02880663, 0x00083983, 0x00D99E63, 0x00883983,
                 0x00F99A63, 0x00100D13, 0x01A82E23, 0x01A42E23,
                 0x00C0006F, 0x02080813, 0xFD9FF06F))
    assert 0 < s < cap
    early = s*s*(Fraction(1, b) + Fraction(1, 2**120))/n
    assert early < Fraction(999, 1000)
    assert Fraction(1, 8192) + Fraction(1, 2**33) + Fraction(1, 2**85) < Fraction(1, 1000)
    steps = 4*s*s + 5*s*(s-1)
    total += steps
    print(row, steps)

limit = 2**36
assert total == 3065177146
assert 22*total < limit < 23*total
assert 23 < 26 and 23 < 2**25 and 23 <= 412
print("23 visits", 23*total, "excess", 23*total-limit)
assert 130*139844304 + 48837822880 == 67017582400 < limit
assert 130*227268934 + 104772528 + 120*2**25 + 26*991986495 == 59467914658
assert 3744996*101 == 4*94561149
