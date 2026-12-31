# A row at a time in ShrinkTrim

G9.3 proposal for the 74 ShrinkTrimB*At*Slice2752 files on S.
Keep each panel theorem and every row theorem with exactly its
current type. Delete the intermediate four-cell theorems and their
append terms. The new proof obligation for row c is

    Direct.row x y c (N+1-c) = true

with the length reduced to a numeral and the two original functions
in place of x and y. Evaluate with decide +kernel. Keep an axiom
report for each row. An empty row also reduces to true.

For fixed c, cells on a concatenation equals the conjunction
of cells on the parts, by List.all_append. By induction on
the list of parts the conjunction is true exactly when cells
on the flattened list is true. The list for a row is range
(N+1-c) using natural subtraction. Thus no numerical comparison
changes when the part lists flatten to this range. In each of
the eight late panels use N = 34 − loss and 35 rows, including
the empty ones. In the early panel use N = 34 and six rows.

Run `python3 -I -B docs/reduction/scripts/RimTrimRow2752.py`
with c62a59a2c available. It checks the target functions, row
lengths, offsets and flattened ranges for 286 rows, 1250 pieces
and 4590 comparisons. Output SHA256
`d80d5172c86bfaac8cd2920177e73cf68f5fce588b071074bcab70a3a00bde19`.

The S files total 358987 B. Counting theorem, proof and report
lines only gives 281667 B old and 43509 B new, saving 238158 B.
No credit for profiler lines, comments, scopes or imports. Disjoint
from the Fusion block change, S1–11 and SourceStructure rows.
Direction neutral, 0 μG and estimated 0 s change for identical
cell count. High resource risk because a row can have 35 cells
instead of four in one kernel decision. Pilot the widest early
and late rows in the queue before using this estimate. If one
row hits the limit keep its old pieces and subtract its savings.
No checker measurement claimed.
