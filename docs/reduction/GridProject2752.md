# Independent check of the degree-28 grid

| ID | Stage | Owner | Evidence | μG | B | CPU s |
|---|---|---|---|---:|---:|---:|
| 10.8.32 | arithmetic audit, fallback only | astra-w20 | GridProject2752.py at 315d20a4c | 0 | 0 incremental | 0 credited |

RimSharedGrid2752 at c228d1101 already removes the grid by
generalizing the degree-28 corollaries. Prefer that. If a
consumer needs the actual name, a direct alternative keeps
the degree-34 grid unchanged. There is no need to store the
normalized table or move to a new representation for degree 34.

In Fresh28 import FusionEarly34DataClosed2752 and define

```lean
def from34 (L : Cap.Grid) : Cap.Grid :=
  (List.range 10).flatMap fun b =>
    (List.range 29).map fun c =>
      (((L[35*b+c]?).getD []).take (29-c)).map fun z =>
        z / (33048000 : ℤ)^6
```

Use from34 ClosedEarly34.grid. For every block b and center c
the output row has index 29b+c by the two ranges. Blocks 5
and 9 stay empty. The remaining rows have exactly 29−c entries
and every retained dividend equals the corresponding old value
times 33048000^6. The script checks this by exact divisibility
and comparison of the entire list of lists. This proves the
finite equality on paper, including length, order and all 58
empty lists. Congruence of Cap.lookup gives equality even on
out-of-range queries. Audit in isolation against the old grid
by kernel equality, retaining all downstream checks. No time
estimate for the fallback, which may repeat divisions.

Run python3 -I -B docs/reduction/scripts/GridProject2752.py.
For 290 lines of comma-separated decimal integers with LF
including the empty rows (3480 values), SHA256 is
`8c59b3b371e1925eb0166f806a97b0d547c6ad696744cc72c547f5657436d981`.
