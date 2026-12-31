"""Compare the descending Horner calculation to CountCert.expsum."""
from math import factorial
from pathlib import Path
import runpy
from timeit import repeat

assert __debug__
data = runpy.run_path(str(Path(__file__).with_name("ReaderPooledForms2752.py")))
xs = [
    (((1 << 40) + cap - 128) * ticket << 80) // d
    for cap, _ in data["entries"]
    for ticket in (745, 820, 828)
    for d in data["den"]
]
Q = 1 << 80


def source(x, m):
    return sum(x**k * (factorial(m) // factorial(k)) * Q**(m-k)
               for k in range(m+1))


def horner(x, m):
    coefficient = value = 1
    for k in range(m, 0, -1):
        coefficient *= k * Q
        value = x * value + coefficient
    return value


assert len(xs) == len(set(xs)) == 54
for x in xs + [0, 1, Q]:
    for m in (0, 1, 2, 89):
        assert source(x, m) == horner(x, m)
for operation in (source, horner):
    print(operation.__name__, min(repeat(lambda: [operation(x, 89) for x in xs],
                                         number=5, repeat=3)) / 5)
