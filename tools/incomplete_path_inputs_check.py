"""Check the diagonal term in the ordered-pair comparison formula."""
from collections import Counter
from pathlib import Path
import re

text = (Path(__file__).resolve().parents[1] / "src/Alias29Alphabet.lean").read_text()
count = 0
for name, n in (("top", 255), ("second", 255), ("middle", 1445), ("last", 2025)):
    words = int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", text)[1], 16)
    for j in range(4):
        f = Counter((words >> (16*i+4*j)) & 15 for i in range(n))
        pairs = sum(a*b for x, a in f.items() for y, b in f.items() if x <= y)
        assert 2*pairs == n*n+sum(c*c for c in f.values())
        count += 1
print(count, "diagonal identities checked")
