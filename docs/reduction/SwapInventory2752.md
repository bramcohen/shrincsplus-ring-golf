# Isolated comparisons for the 23 largest source savings

The qualifying S rows of WritingPlan2752 together save **5309670
raw Lean bytes** if all pass. This takes the union of 41 roots
from 408765287 to 403455617 bytes, excluding nested sources on
both sides. The six smaller positive cuts account for the
remaining 15934 bytes of the full plan. The plan already assumes
these substitutions in its forecast.

Each revision below has one paper commit as parent and
d567274d446ca8cf5e1454e2cc4c305627e170eb as grandparent.
Tests were submitted for the indicated roots. Source scans gave
zero findings. Neither compilation nor CPU savings are claimed.

| Batch | Row | Revision | Lean files | Probe roots | Raw bytes saved in isolation |
|---:|---|---|---:|---:|---:|
| 1 | S11 | e3b1f2aae4 | 47 | 41 | 1997791 |
| 1 | S06 | 0d51bdf12c | 5 | 24 | 619258 |
| 1 | S10 | a4acb95973 | 133 | 41 | 544319 |
| 2 | S07 | 7df3d2a467 | 46 | 7 | 513098 |
| 2 | S09 | 64205222c1 | 9 | 10 | 381259 |
| 2 | S12 | d93714dc3e | 16 | 40 | 205296 |
| 3 | S01 | 16c184364b | 84 | 2 | 170516 |
| 3 | S08 | 00df4d1c4c | 4 | 7 | 128029 |
| 3 | S19 | 58d5142e14 | 2 | 41 | 112150 |
| 4 | S15 | 7600961777 | 4 | 27 | 98364 |
| 4 | S20 | 5faf55a98a | 7 | 41 | 89346 |
| 4 | S14 | 7c857af5e9 | 1 | 10 | 82923 |
| 5 | S04 | 06f9a36e7a | 2 | 7 | 74211 |
| 5 | S03 | 743641b425 | 1 | 5 | 50729 |
| 5 | S18 | 40bb42d2d2 | 3 | 10 | 42617 |
| 6 | S05 | e113757da7 | 1 | 5 | 38237 |
| 6 | S17 | 98d8b75d6e | 1 | 40 | 30229 |
| 6 | S21 | 884b37c698 | 1 | 10 | 25984 |
| 7 | S02 | 7cab25db70 | 1 | 5 | 24404 |
| 7 | S13 | 677ad645ce | 2 | 5 | 20626 |
| 7 | S22 | e732c34008 | 1 | 40 | 20892 |
| 8 | S30 | e7a6fcea1e | 7 | 41 | 18758 |
| 8 | S25 | ec778dc65f | 2 | 41 | 12714 |

## Reproducing the union

For each row follow the original imports from each root. Probe
that root if this set intersects the replaced Lean paths. The
23 lists have 500 entries with repetition. For size, replace
the import lists of the changed modules, traverse again and sum
each reachable source once. All 377 distinct Lean files match
2ca184d20 at their original paths. The only overlap is
ImageStreamCodec2752 in S08, S18, S13 and S25.

The union retires 145 modules from the closure and brings in 57.
MorePairsAudit, Uniform2752FinalPOptionalTops and TrioOptionalWide
remain available outside it. The isolated savings sum to 5301750.
The combined result recovers three duplicate decoder charges of
2640 bytes each. To reconstruct just this Lean tree from 2ca184d20,
take ShrinkSmallPlane2752 and Uniform2754SmallBuilt0 through
Uniform2754SmallBuilt5 from d567274d44. The lakefile at 2ca184d20
already has the required globs. Its generators cover the full
combination. The isolated generator options select individual
streams for checking without the other consumers.
