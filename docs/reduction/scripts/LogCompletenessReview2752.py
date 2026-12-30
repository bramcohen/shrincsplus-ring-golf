"""Audit the packed log code, HT3 schedule and direct completeness budget."""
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


def schedule():
    caps = [1, 7183, 1492, 543, 263, 180, 144, 140, 14, 13, 5]
    ends = [2, 4, 8, 16, 32, 64, 128, 206, 256, 412, 824]
    cap = {v: next(c for c, end in zip(caps, ends) if v < end)
           for v in range(1, 824)}
    headers = set()
    for v in range(2, 824):
        depth = v.bit_length()-1
        hdr = ((1, v-(100 if v < 512 else 512), 0) if v >= 412
               else (2, v-2**depth, 8-depth))
        assert hdr not in headers and 0 <= hdr[1] < 4096 and 0 <= hdr[2] < 32
        headers.add(hdr)
    for j in range(1, 412):
        assert cap[2*j] == cap[2*j+1] and 4*cap[2*j] <= 2**15
    assert sum(4 if j < 103 else 1 for j in range(1, 412)) == 717


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    src = Path(__file__).resolve().parents[3] / "src"
    log = read_code(src / "SignLogImage2752.lean" if len(sys.argv) == 1 else Path(sys.argv[1]))
    assert digest(log) == "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5"
    print("26-payment log", digest(log))
    if len(sys.argv) == 3:
        cap = read_code(Path(sys.argv[2]))
        assert digest(cap) == "eb9d8170d58ff9752e434eea4de4a8845bdefaa05c47625c701eb69b5b951ce3"
        assert sum(x != y for x, y in zip(log, cap, strict=True)) == 80
        print("15-payment log", digest(cap), "80 changes")
    schedule()
    key, tail, floor = F(717, 2**142), F(1, 2**395), F(1, 2**128)
    assert key < F(2047, 2**139) == floor - 2**256*tail
    assert (floor-key)/2**256-tail == F(15659, 2**398)
    print("822 distinct site headers, 411 sibling checks, budget PASS")


if __name__ == "__main__":
    main()
