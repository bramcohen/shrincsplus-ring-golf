"""Exact endpoint checks for the unframed-reader estimate.

Run with Python 3.11 or later. Each row gives the two endpoint bounds
for an affine function of the unused weight. No horizon sampling.
"""

from fractions import Fraction


def require(condition):
    if not condition:
        raise ArithmeticError("failed reader price check")


def label_mass(bits, modulus):
    # A full answer consists of 128 low bits and two more 64-bit limbs.
    # Check every residue, including those with one fewer representative.
    sizes = [1 + ((1 << 64) - 1 - r) // modulus for r in range(modulus)]
    require(sum(sizes) == 1 << 64)
    require(max(sizes) == ((1 << 64) + modulus - 1) // modulus)
    counts = [n << (128 - bits + 64) for n in sizes]
    require(sum(counts) << bits == 1 << 256)
    return Fraction(max(counts), 1 << 256)


def main():
    floor = Fraction(1, 1 << 128)
    m = label_mass(121, 131)
    guard = label_mass(121, 135)
    root = label_mass(120, 131)
    require(root == 2 * m)
    require(24 * m < 1)
    ceiling = m / (1 - 24 * m)
    menu = (Fraction(256, 131) + Fraction(1, 1 << 51)) * floor
    price = Fraction((1 << 59) + 131, 131 << 179)
    require(menu == price and 0 < guard < m <= ceiling <= floor < price <= 1)

    rows = {
        "menu": (ceiling, m),
        "quarter": (m, m),
        "owner": (0, root),
        "ordinary": (m, m),
        "row45.d33": (guard, m),
        "row45.d34": (floor, guard),
        "secret": (floor, 0),
        "two_ceiling": (ceiling, ceiling),
    }
    for name, (fee, mark) in rows.items():
        margin0 = (floor - fee) / floor
        margin1 = (price - fee - mark) / floor
        require(fee >= 0 and mark >= 0 and margin0 >= 0 and margin1 >= 0)
        print(name, "margins in floor units", margin0, margin1)
    # Interchanging the two output bounds at the exceptional degree
    # would exceed the available price.
    require(floor + m > price)
    print("checked", len(rows), "pairs at both endpoints")
    print("guard margin in floor units", (price - floor - guard) / floor)


if __name__ == "__main__":
    main()
