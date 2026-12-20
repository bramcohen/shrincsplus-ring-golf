"""Compare the packed physical alphabet to the weighted word specification."""
from itertools import product
from pathlib import Path
import re

source = (Path(__file__).resolve().parents[1]/"src/Alias29Alphabet.lean").read_text()
for name, cap, radix in (("middle", 8, 1445), ("last", 7, 2025)):
    packed = int(re.search(rf"def {name} : Nat := (0x[0-9a-fA-F]+)", source)[1], 16)
    spec = [w for w in product(range(cap+1),repeat=4) if sum(w)==12]
    physical = [tuple((packed >> (16*i+4*j)) & 15 for j in range(4)) for i in range(radix)]
    expected = [w for k,w in enumerate(spec)
                for _ in range(k*radix//len(spec), (k+1)*radix//len(spec))]
    print(name, len(spec), len(physical), physical == expected)
    assert physical == expected
