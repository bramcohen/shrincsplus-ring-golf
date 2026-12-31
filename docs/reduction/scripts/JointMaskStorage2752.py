"""Size the mask tables queried on ordinary supports. Do not emit the tables."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
import Uniform2754WorkerThreeInteriorFold as F

keys = set()
prices = {}
for q in range(4,29):
    for u in (16,32,64):
        for b in range(11):
            book = min(b,2) if b < 8 else 3
            sites = F.X.basic(u,q)[4*b:4*b+4]
            active = [i for i,s in enumerate(sites) if s]
            support = sum(1<<i for i in active)
            assert active == [i for i in range(4) if u << (4*b+i) > 1024]
            for d in [-1]+active:
                keys.add((book,support,d))
    prices[q] = len(set(F.X.F.coverage(q)[2:]))
print("keys",sorted(keys))
print("tariff counts excluding 0,1",prices,sum(prices.values()))
total = Counter()
seen = set()
used = set()
for book,support,d in sorted(keys):
    table = F.masks(book,support,d)
    row = Counter()
    for (c,h,m), pair in sorted(table.items()):
        row['cells'] += 1
        cost = sum((x.bit_length()+3)//4+2 if x else 1 for x in pair)
        row['hex'] += cost
        row['binary'] += sum((x.bit_length()+7)//8 for x in pair)
        if pair not in seen:
            row['unique_hex'] += cost
            seen.add(pair)
        if d<0 and m>0 or d>=2 and book==3 and m==4:
            continue
        row['used_hex'] += cost
        if pair not in used:
            row['unique_used_hex'] += cost
            used.add(pair)
    print(book,support,d,dict(row))
    total.update(row)
print(len(keys), len(seen), len(used), dict(total))
