"""Check the owner selector bytes against alternating square discovery."""
from pathlib import Path
import re


def main():
    src = Path(__file__).resolve().parents[3] / "src" / "SignImage2752.lean"
    data = src.read_text().split("def payload :", 1)[1].split("]", 1)[0]
    blocks = re.findall(r"0x[0-9a-fA-F]+", data)
    assert len(blocks) >= 89
    table = b"".join(int(x, 16).to_bytes(256, "little") for x in blocks[84:89])
    order = []
    for d in range(25):
        order.extend((d, j) for j in range(d))
        order.extend((j, d) for j in range(d + 1))
        assert len(order) == (d + 1) ** 2
    for size, count in ((5, 25), (25, 616), (17, 274), (15, 211)):
        assert count <= size * size
        for i, (x, y) in enumerate(order[:count]):
            assert x < size and y < size
            assert (table[2*i], table[2*i+1]) == (x, y), (i, x, y)
        print(f"{size} by {size}, first {count} pairs agree")


if __name__ == "__main__":
    main()
