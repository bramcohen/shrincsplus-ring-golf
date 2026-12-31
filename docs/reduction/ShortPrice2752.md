# Conditional price after the consumer trials

Run python3 -I -B docs/reduction/scripts/ShortPrice2752.py with the
objects in FrontReplayPrice2752 and the four revisions below. For
inventory verification append the frozen DIR, REPORT and path to
IssuedRoots2752.py. This checks distinct source sets, the three
cache choices and the two supplier alternatives. The 32 MiB limit
is still missed even if all trials succeed.

| Group | Old charge B | New source B | Saving B |
|---|---:|---:|---:|
| FrontReplayPrice including the shared codec | 803664 | 182401 | 621263 |
| Both consumers, fields, chunks and payload helper at 91aa568cd | 120362 | 51665 | 68697 |
| Alphabet with enumeration at 91aa568cd | 12481 | 3448 | 9033 |
| Warm data at 50e11beb7 | 23319 | 11686 | 11633 |
| Header tickets at 50e11beb7 | 17155 | 9995 | 7160 |

Keep the reference audits at a50a432a3 and 34e2c2bad separate from
the packaging branch. Only the latter branch changes the consumers.
For the signer retain the e8da4100f payload charge in the comparison
and keep the separate log replay unchanged. The warm and header rows
replace W19.50 and W19.59 if those alternatives are being considered.
The warm import no longer reaches only Init. Check its cost including
dependencies. These are source substitutions, without a runtime or
security charge reduction.

| Minimal supplier | CachedRows | Route B | Over B |
|---|---|---:|---:|
| Shared recursion | 4154bdc79 | 34640183 | 1085751 |
| Shared recursion | 2e65da081 | 34542522 | 988090 |
| Shared recursion | d1d43930d | 34525537 | 971105 |
| Prior suffix | 4154bdc79 | 34641494 | 1087062 |
| Prior suffix | 2e65da081 | 34543833 | 989401 |
| Prior suffix | d1d43930d | 34526848 | 972416 |

The prior suffix option e26b605c1 costs 1311 extra bytes. In separate
small import-free Lean trials the seven list totals took 14.221 and
4.693 seconds including startup with sampled peaks 599261184 and
623034368 B. In a third trial all 147 packed values compared equal and
repacking every sparse result returned the original. These timings
include neither imported elaboration nor the tab_ok kernel comparisons.
The baseline trial goes through the full retained walk at 92cc77e0c.
Timing the changed supplier at MinimalLookup alone cannot establish
a speedup of the complete walk. Neither timing is a queue result.
