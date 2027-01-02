"""Generate and check the conditional K = 5713 ordinary grid (item 13).

See docs/reduction/CandidateOrdinaryTables.md. No common repair, header,
high or distinct-place costs enter this file.
"""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from math import ceil, comb
from pathlib import Path
import re
import subprocess
import sys

from . import CandidateProduct, CandidateProductRows

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "data/CandidateOrdinaryTables.sha256"
# Width -> (bank index, position count without 2^18, slot numerator).
WIDTHS = {16: (0, 299520, 745), 32: (1, 105984, 820), 64: (2, 3200, 828)}
GRID = [(q, u) for q in range(1, 29) for u in WIDTHS]
PRODUCT = {(q, 16) for q in range(6, 28)} | {(q, 32) for q in range(9, 27)}
ALIGNED = set(GRID) - PRODUCT

def _pooled_nat(token):
    if re.fullmatch(r"[0-9]+", token):
        return int(token)
    match = re.fullmatch(r'\(eval% B "([^"]+)"\)', token)
    if not match:
        raise ValueError(f"unexpected pooled numeral: {token!r}")
    # Alias29Pooled.B uses printable ASCII from # to ~ except comma, hyphen and backslash.
    value = 0
    for char in match[1]:
        if not "#" <= char <= "~" or char in ",-\\":
            raise ValueError(f"invalid pooled digit: {char!r}")
        n = ord(char)
        value = value * 89 + n - (35 if n < 44 else 37 if n < 92 else 38)
    return value


@cache
def bank(t):
    source = (ROOT / "src/Alias29Pooled.lean").read_text(encoding="utf-8")
    rows = re.findall(rf"^ *if k = {t} then \[(.*)\] else *$", source, flags=re.MULTILINE)
    if len(rows) != 1:
        raise ValueError(f"expected one pooled bank for t={t}")
    values = [_pooled_nat(token.strip()) for token in rows[0].split(",")]
    if len(values) < 29 or values[0] != 0:
        raise ValueError(f"expected leading zero and loads 1–28 for t={t}")
    return values


def weight(u, q):
    t, n, a = WIDTHS[u]
    mass = Fraction(2**18 * n * bank(t)[q], 2**200)
    unit = CandidateProduct.unit_cap(a)
    return 10**6 * mass * unit


def aligned(u, q, pack):
    """Mean.aligned at index zero, least significant 160-bit lane first."""
    if not 0 <= pack < 1 << (160 * (q + 1)):
        raise ValueError(f"invalid Mean.pack at q={q}, u={u}")
    total = sum(comb(q, k) * (u - 1)**(q - k) * ((pack >> (160 * k)) % 2**160)
                for k in range(q + 1))
    return Fraction(total, u**q * 2**244)


def read_aligned():
    """Use the public reader only for its embedded index-zero packs."""
    reader = ROOT / "docs/reduction/scripts/Uniform2754WorkerThreeOrdinary.py"
    data = subprocess.check_output([sys.executable, "-IB", reader, "--aligned"])
    if sha256(data).hexdigest() != "bcec7b9c62da709cbd9aaac7e34201074bb8f0c885973dd41889c03b544e6f27":
        raise ValueError("aligned input SHA-256 mismatch")
    return {(int(q), int(u)): int(pack, 16)
            for q, u, pack in map(bytes.split, data.splitlines())}


def assemble(products, means):
    """Combine exact (E, M0) pairs and aligned packs on the same grid."""
    if products.keys() != PRODUCT or means.keys() != ALIGNED:
        raise ValueError("expected the 40 Product cells and 44 aligned cells")
    lines = []
    for q, u in GRID:
        if (q, u) in PRODUCT:
            e, m0 = products[q, u]
        else:
            e = m0 = aligned(u, q, means[q, u])
        if any(type(x) not in (int, Fraction) or x < 0 for x in (e, m0)):
            raise ValueError(f"expected nonnegative rationals at q={q}, u={u}")
        lines.append(f"{q} {u} {e} {m0}\n")
    return "".join(lines).encode("ascii")


def read_rows(data, keys):
    rows = data.decode("ascii").splitlines(keepends=True)
    if len(rows) != len(keys):
        raise ValueError(f"expected {len(keys)} rows, got {len(rows)}")
    number = r"([0-9]+(?:/[1-9][0-9]*)?)"
    for (q, u), line in zip(keys, rows):
        match = re.fullmatch(rf"{q} {u} {number} {number}\n", line)
        if not match:
            raise ValueError(f"invalid or misplaced row for q={q}, u={u}")
        e, m0 = map(Fraction, match.groups())
        if line != f"{q} {u} {e} {m0}\n":
            raise ValueError(f"noncanonical row for q={q}, u={u}")
        yield (q, u), (e, m0)


def read_products(data):
    return dict(read_rows(data, sorted(PRODUCT)))


def subtotals(data):
    """Recompute both sums from the emitted bytes, without the generator inputs."""
    product = [Fraction(0), Fraction(0)]
    aligned_sum = [Fraction(0), Fraction(0)]
    for (q, u), (e, m0) in read_rows(data, GRID):
        if (q, u) in ALIGNED and e != m0:
            raise ValueError(f"aligned columns differ at q={q}, u={u}")
        subtotal = product if (q, u) in PRODUCT else aligned_sum
        w = weight(u, q)
        subtotal[0] += w * e
        subtotal[1] += w * m0
    total = tuple(x + y for x, y in zip(product, aligned_sum))
    return [tuple(product), tuple(aligned_sum), total]


def nano(value):
    return ceil(value * 10**9)


def check(data):
    totals = subtotals(data)
    # Round only after summing. The total is not a sum of rounded subtotals.
    expected = [(9057225203863, 27802602123923),
                (133733789496, 133733789496),
                (9190958993358, 27936335913419)]
    for name, pair, target in zip(("Product", "Aligned", "Ordinary"), totals, expected, strict=True):
        actual = tuple(map(nano, pair))
        if actual != target:
            raise ValueError(f"{name}: expected {target} billionths of a μG, got {actual}")
    digest = sha256(data).hexdigest()
    if MANIFEST.read_bytes() != f"{digest}  CandidateOrdinaryTables.txt\n".encode("ascii"):
        raise ValueError(f"ordinary table SHA-256 mismatch: got {digest}")


def generate():
    survivors, edges = CandidateProductRows.generate()
    rows = {}
    for q, u in sorted(PRODUCT):
        rows[q, u] = CandidateProduct.cell(q, u, survivors, edges)
    data = CandidateProductRows.serialized(rows)
    digest = sha256(data).hexdigest()
    if digest != "48ce97c8f19cf7dac3ed8858c6c1cec7637ed0bf68e5ae46e67c020a2a25ce5e":
        raise ValueError(f"Product SHA-256 mismatch: got {digest}")
    return assemble(read_products(data), read_aligned())


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--check", type=Path, help="verify an existing grid without regenerating it")
    args = parser.parse_args()
    try:
        data = args.check.read_bytes() if args.check else generate()
        check(data)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    if not args.check:
        sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
