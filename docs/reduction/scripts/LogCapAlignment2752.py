from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
from argparse import ArgumentParser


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


def signer(path, name):
    pattern = (rf"^def {name} : Submission :=\s*submission Keygen\.Image2752\.image "
               r"([\w.]+) Verifier\.image\s*$")
    value, = re.findall(pattern, path.read_text(), re.MULTILINE)
    return value


def selection(src, strict):
    assert signer(src / "SignLogImage2752.lean", "sub") == "image"
    images = src / "Images2752.lean"
    current = signer(images, "images2752")
    assert current in ("Signer.image", "SignerLog.image")
    packed = src / "SignLogCode2752.lean"
    if packed.exists():
        assert digest(read_code(packed)) == CAP
        if current == "SignerLog.image":
            assert signer(images, "legacy2752") == "Signer.image"
            print("rebound, both select capped signer")
            return
        print("split, images2752 still legacy")
    else:
        assert current == "Signer.image"
        assert digest(read_code(src / "SignLogImage2752.lean")) == OLD
        print("pre-split, images2752 legacy and sub uncapped")
    if strict:
        raise SystemExit("Expected both submissions to select the capped signer")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser()
    parser.add_argument("--src", type=Path, default=Path(__file__).resolve().parents[3] / "src")
    parser.add_argument("--require-rebind", action="store_true")
    parser.add_argument("cap", type=Path, nargs="?")
    parser.add_argument("old", type=Path, nargs="?")
    args = parser.parse_args()
    selection(args.src, args.require_rebind)
    if args.cap:
        cap = read_code(args.cap)
        assert digest(cap) == CAP
        print("capped code", CAP)
        if args.old:
            old = read_code(args.old)
            assert digest(old) == OLD
            assert sum(a != b for a, b in zip(cap, old, strict=True)) == 80
            print("80 changed words")
    blocks = ledger(650000, 1, 9000000, 0)
    ordinary = ledger(4415500000, 470, 2830000000, 1000000)
    assert (blocks, ordinary) == (139844304, 48837822880)
    assert 130 * blocks + ordinary == 67017582400 < 2**36
    assert 502029 <= 2752 * 200
    assert F(717, 2**142) + F(2**256, 2**395) == F(725, 2**142) < F(1, 2**128)
    print("ledger and completeness arithmetic pass")


if __name__ == "__main__":
    main()
