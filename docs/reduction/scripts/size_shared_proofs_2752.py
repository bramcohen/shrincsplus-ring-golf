"""Rank retained proof bodies in three source families before minification."""
from collections import defaultdict
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
from size_repeat_2752 import fragments, parse_module

groups = defaultdict(list)
for family in ("LargeFirst", "Retained", "Sweep"):
    paths = sorted(Path(sys.argv[1]).glob("Uniform2752" + family + "*.lean"))
    total = bodies = proofs = decisions = 0
    for path in paths:
        raw = path.read_bytes()
        total += len(raw)
        for b in parse_module(path.stem, raw.decode()).blocks:
            for kind, body in fragments(b):
                if kind != "proof":
                    continue
                n = len(body.encode())
                bodies += n
                proofs += 1
                decisions += int("decide" in body)
                groups[re.sub("[0-9]+", "#", body)].append((n, path.stem, b.names, body))
    print(family, len(paths), total, proofs, bodies, decisions)
rank = sorted((sum(n for n, *_ in rows) - max(n for n, *_ in rows), key)
              for key, rows in groups.items() if len(rows) > 1)
for size, key in rank[-20:][::-1]:
    rows = groups[key]
    print(size, len(rows), rows[0][1:3], rows[0][3][:60].replace("\n", " "))
