from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import sys


def read_code(path):
    body = path.read_text().split("def code :", 1)[1].split("def image :", 1)[0]
    chunks = re.findall(r"blocks 32 (\d+) \[([^\]]+)\]", body)
    assert [int(n) for n, _ in chunks] == [64, 6]
    code = []
    for n, data in chunks:
        for item in data.strip().rstrip(",").split(","):
            value = int(item.strip(), 0)
            assert 0 <= value < 1 << (32*int(n))
            code.extend((value >> (32*i)) & 0xffffffff for i in range(int(n)))
    assert len(code) == 8006
    return code


def digest(words):
    return sha256(b"".join(x.to_bytes(4, "little") for x in words)).hexdigest()


OLD = "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5"
CAP = "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"


def ledger(entry, scan, attempt, finish):
    delta = attempt - 2**21 * scan
    assert delta > 0
    value = entry + 2**25 * scan + attempt + 14 * delta + finish
    assert value == entry + 2**22 * scan + 15 * attempt + finish
    return value


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = Path(__file__).resolve().parents[3] / "src"
    if len(sys.argv) > 3:
        raise SystemExit("Expected optional capped code and old log files")
    if len(sys.argv) > 1 or (src / "SignLogCode2752.lean").exists():
        cap = read_code(Path(sys.argv[1]) if len(sys.argv) > 1 else src / "SignLogCode2752.lean")
        assert digest(cap) == CAP
        print("capped code", CAP)
        if len(sys.argv) == 3:
            old = read_code(Path(sys.argv[2]))
            assert digest(old) == OLD
            assert sum(a != b for a, b in zip(cap, old, strict=True)) == 80
            print("80 changed words")
    else:
        assert digest(read_code(src / "SignLogImage2752.lean")) == OLD
        print("pre-split code only, supply SignLogCode2752.lean to check cap")
    blocks = ledger(650000, 1, 9000000, 0)
    ordinary = ledger(4415500000, 470, 2830000000, 1000000)
    assert (blocks, ordinary) == (139844304, 48837822880)
    assert 130 * blocks + ordinary == 67017582400 < 2**36
    assert 502029 <= 2752 * 200
    assert F(717, 2**142) + F(2**256, 2**395) == F(725, 2**142) < F(1, 2**128)
    print("ledger and completeness arithmetic pass")


if __name__ == "__main__":
    main()
