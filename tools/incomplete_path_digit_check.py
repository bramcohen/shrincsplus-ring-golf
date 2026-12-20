"""Compare every actual digit-pair count with the path send table."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re

src = Path(__file__).resolve().parents[1] / "src"
words = (src / "Alias29Alphabet.lean").read_text()
data = (src / "Uniform2754IncompletePathData.lean").read_text()
prices = literal_eval(data.split("def SD : List Qp :=")[1].split("]")[0].strip()+"]")
assert len(prices) == 44
for t, fee in enumerate(prices):
    name, n = (("top", 255) if t < 4 else ("second", 255) if t < 8 else
               ("middle", 1445) if t < 32 else ("last", 2025))
    code = int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", words)[1], 16)
    freq = Counter((code >> (16*i+4*(t % 4))) & 15 for i in range(n))
    pairs = sum(a*b for x, a in freq.items() for y, b in freq.items() if x <= y)
    assert (pairs, n*n) == fee
print(len(prices), "physical send prices checked")
