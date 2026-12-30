"""Check the five alphabet windows and decoder radix in the 2752 sign data."""
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"


def positions():
    checks = 0
    for height in (4, 5, 6):
        width = 1 << height
        for row in range(46):
            next_width = min(1 << (height + row + 1), 2049)
            for index in range(width):
                for bit in (0, 1):
                    for column in (2 * index + bit, 2 * index + (1 - bit)):
                        reduced = column - 2049 if column >= 2049 else column
                        assert 0 <= reduced < next_width
                        assert reduced == column % 2049
                        checks += 1
            width = next_width
    return checks


def bounds(name, raw):
    cap = {"top": 7, "second": 6, "middle": 8, "last": 7}
    for start in range(0, len(raw), 2):
        x = int.from_bytes(raw[start:start + 2], "little")
        if name == "guard":
            assert x % 16 <= 11 and (x >> 4) % 16 <= 13 and (x >> 8) + 13 <= 35
        else:
            assert all((x >> (4 * i)) % 16 <= cap[name] for i in range(4))


def check():
    image = (SRC / "SignImage2752.lean").read_text()
    blocks = image.split("def payload :")[1].split("def image")[0]
    data = b"".join(int(w, 16).to_bytes(256, "little")
                    for w in re.findall(r"0x[0-9a-fA-F]+", blocks))
    assert len(data) == 40960
    alphabet = (SRC / "Alias29Alphabet.lean").read_text()
    start = 0xffc000 - 0xff6000
    cursor = start
    for name, length in (("top", 510), ("second", 510), ("middle", 2890),
                         ("last", 4050), ("guard", 510)):
        value = re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", alphabet)
        assert value, name
        expected = int(value[1], 16).to_bytes(length, "little")
        assert data[cursor:cursor + length] == expected, name
        bounds(name, expected)
        cursor += length
    at = 16776328 - 0xff6000
    radix = int.from_bytes(data[at:at + 8], "little")
    assert radix == 274941996890625
    print(f"{positions()} column checks, {(cursor - start) // 2} alphabet words in range")
    print(f"{cursor - start} alphabet bytes matched, radix {radix}")


if __name__ == "__main__":
    check()
