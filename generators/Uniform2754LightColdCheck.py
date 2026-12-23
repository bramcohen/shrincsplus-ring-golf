"""Pack the six witnesses of Uniform2754LightFeeCheck.tableBound_of_feeCheck.

Run python3 Uniform2754LightColdCheck.py M < cells.txt. Supply one line
per (i,j), in any order, with six whitespace-separated natural numbers
(decimal or 0x-prefixed): i j cold0 cold2 price01 price23. The last two
columns already include the two tableJ contributions of their group.
Use 0 <= i <= min(25,M) and 0 <= j <= M-i.

Output M b A C X Y as Lean numerals. The packer checks layout and carries.
The input bounds and the scaled product still require proofs.
"""
import argparse
import sys


def pack_row(m, cells):
    """Return (M,b,A,C,X,Y) from a mapping (i,j) -> (cold0,cold2,U,V)."""
    if type(m) is not int or not 0 <= m <= 28:
        raise ValueError("M must be in 0..28")
    left, right = [], []
    a = c = 0
    for i in range(min(25, m) + 1):
        width = m - i + 1
        start = len(left)
        left.extend([0] * (2 * width))
        right.extend([0] * (2 * width))
        for j in range(width):
            if (i, j) not in cells:
                raise ValueError(f"missing cell {(i, j)}")
            u, v, p, q = cells[i, j]
            if any(type(t) is not int or t < 0 for t in (u, v, p, q)):
                raise ValueError(f"invalid natural in cell {(i, j)}")
            x, y = start + j, start + width + j
            left[x], left[y] = u, v
            right[x], right[y] = p, q
            # The masks must include every occupied bit, even below the maximum.
            a |= u | v
            c |= p | q
    n = len(left)
    if 2 * len(cells) != n:
        raise ValueError("unexpected cell outside the triangle")
    size = (max(1, a, c, n * a * c).bit_length() + 7) // 8

    def word(digits):
        return int.from_bytes(b"".join(t.to_bytes(size, "little") for t in digits), "little")

    return m, 8 * size, a, c, word(left), word(reversed(right))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("M", type=int)
    args = parser.parse_args()
    cells = {}
    try:
        for line_no, line in enumerate(sys.stdin, 1):
            if not line.strip():
                continue
            i, j, u, v, p, q = (int(t, 16 if t.lower().startswith("0x") else 10)
                                for t in line.split())
            if (i, j) in cells:
                raise ValueError(f"duplicate cell {(i, j)} on line {line_no}")
            cells[i, j] = u, v, p, q
        m, b, *words = pack_row(args.M, cells)
    except ValueError as error:
        parser.error(str(error))
    print(m, b, *map(hex, words))


if __name__ == "__main__":
    main()
