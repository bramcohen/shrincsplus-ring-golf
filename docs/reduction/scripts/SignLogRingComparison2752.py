"""Check the five alphabet windows and decoder radix in the 2752 sign data."""
from pathlib import Path
import re

SRC = Path(__file__).resolve().parents[3] / "src"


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
        cursor += length
    at = 16776328 - 0xff6000
    radix = int.from_bytes(data[at:at + 8], "little")
    assert radix == 274941996890625
    print(f"{cursor - start} alphabet bytes matched, radix {radix}")


if __name__ == "__main__":
    check()
