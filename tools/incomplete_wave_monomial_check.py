"""Check that sparse filtering retains precisely the positive eligible triples."""
from itertools import product


def check():
    tested = 0
    for cap in range(9):
        for a in range(cap+1):
            def coefficient(j, l, e):
                return (j + 3*l + 7*e) % 5
            rows = [(j, l, e, coefficient(j, l, e))
                    for j in range(cap-a+1) for l in range(j+1) for e in range(j+1)
                    if coefficient(j, l, e) != 0]
            for j, l, e in product(range(cap+2), repeat=3):
                expected = j+a <= cap and max(l, e) <= j and coefficient(j, l, e) > 0
                assert rows.count((j, l, e, coefficient(j, l, e))) == int(expected)
                tested += 1
    print(tested, "sparse monomial membership checks")


if __name__ == "__main__":
    check()
