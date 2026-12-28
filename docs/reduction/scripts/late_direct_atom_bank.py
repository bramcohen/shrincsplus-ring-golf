"""Pack the terminal affine records into blocks and verify the readback."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from late_direct_atoms import table
from late_direct_blocks import stream


def source(name, words):
    return f"  {name} j :=\n    " + stream(words).replace("\n", "\n    ")


def generate():
    headers, data = [], []
    for c in range(3):
        for m in range(4):
            for neg in range(2):
                row = table(c, m, neg) if m < 2**c else []
                assert len(row) < 512
                headers.append((len(data) << 9) + len(row))
                data.extend(row)
    blocks = [sum(x << (180*j) for j, x in enumerate(data[k:k+32]))
              for k in range(0, len(data), 32)]
    for t, h in enumerate(headers):
        c, rem = divmod(t, 8)
        row = [blocks[j >> 5] >> (180*(j & 31)) & (2**180-1)
               for j in range(h >> 9, (h >> 9)+(h & 511))]
        assert row == (table(c, rem//2, rem % 2) if rem//2 < 2**c else [])
    return "\n".join([
        "import LateDirectAtoms",
        "",
        "namespace Uniform2754.LateProduct.Fast.Bank.Atoms",
        "",
        "def concrete : BankData where",
        source("header", headers),
        source("body", blocks),
        "",
        "end Uniform2754.LateProduct.Fast.Bank.Atoms",
    ])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print(generate())
