"""Compare both orientations of the SmallReplay moment sums."""
from collections import Counter
from pathlib import Path
import runpy

assert __debug__
pilot = runpy.run_path(str(Path(__file__).with_name("ReaderSmallGroup2752.py")))
totals = Counter()
for s,rows in pilot["tables"].items():
    if s>=3:
        rows = pilot["raw_tables"][s]
    ref = {(k,m):sum(h*a**k*c**m for a,c,h in rows) for k in range(9) for m in range(9-k)}
    scores = []
    for transpose in (False,True):
        table = [(c,a,h) if transpose else (a,c,h) for a,c,h in rows]
        counts = Counter()
        for j in range(9):
            fibers = Counter()
            for x,y,h in table:
                if j and not y:
                    continue
                fibers[x] += h*y**j
                counts["inner"] += 1
            total = sum(fibers.values())
            active = [(x,w) for x,w in fibers.items() if x and w]
            for i in range(9-j):
                key = (j,i) if transpose else (i,j)
                assert ref[key]==(sum(w*x**i for x,w in active) if i else total)
                counts["outer"] += len(active) if i else 0
        scores.append((counts["inner"]+counts["outer"],transpose,counts))
    best,swap,counts = min(scores)
    print(s,len(rows)*45,scores[0][0],scores[1][0],swap,counts)
    totals.update(counts)
    totals.update(before=len(rows)*45,after=best)
print(totals)
