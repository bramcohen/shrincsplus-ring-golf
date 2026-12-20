"""Check all send fees by the sixteen digit frequencies."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

src = Path(__file__).resolve().parents[1] / "src"
words = (src / "Alias29Alphabet.lean").read_text()
data = (src / "Uniform2754IncompletePathData.lean").read_text()
prices = literal_eval(data.split("def SD : List Qp :=")[1].split("]")[0].strip()+"]")
assert len(prices) == 44
for t, (a, b) in enumerate(prices):
    name, n = (("top", 255) if t < 4 else ("second", 255) if t < 8 else
               ("middle", 1445) if t < 32 else ("last", 2025))
    code = int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", words)[1], 16)
    freq = Counter((code >> (16*i+4*(t % 4))) & 15 for i in range(n))
    assert b > 0 and Fraction(a, b) == (1+sum(Fraction(freq[j], n)**2 for j in range(16)))/2
print(len(prices), "send fees from digit frequencies checked")
