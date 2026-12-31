# Independent audit of the scalar C and E split

No mismatch found in the counts or proposed statement composition.
This audits the proposal, before any candidate split modules. It
does not check Lean elaboration, imports, peak memory or build time.

Use the source at 1c37db3f2295bb15074ce1b23556db22157264b1 and
ScalarSplit2752.md at 16c189109047fdb624c0393bff3dd8b29800af67
on bramcohen/astra-w23-census. With both git objects available run
`python3 -I -B docs/reduction/scripts/ScalarSplitAudit2752.py`.
Stdout SHA256 is
60fe3478a6afa1734e807c5d42cff927d9fcfc801a2d0953cb92b85c37bcc90b.

## Recount

Read the sixteen (q,u) pairs from valT declarations, check the
12(q+1) hexadecimal leaves per cell, all 224 individual decision
targets and the ten reported line boundaries. For each b from 0
through 10 and k from 0 through q, N=q−k. For each w,m through N
enumerate every i through w and j through N−w, counting even
failed tests. Independently count the guarded i loop and evaluate
the two exact integer sums with SmallBank.num and den for that
cell and block. Cache equal (N,u,b) evaluations but charge every
occurrence. No valT or fullLow value enters the selector matrix.

| Scope | Rows | Dot terms | Pair tests | Diagonal tests | Radius checks | Radius terms |
|---|---:|---:|---:|---:|---:|---:|
| C | 1584 | 5390550 | 15254283 | 2185513 | 11088 | 138138 |
| E | 1672 | 6402308 | 18657023 | 2588685 | 11880 | 153186 |
| 26_16 | 297 | 2058210 | 6571719 | 823977 | 2277 | 36102 |
| 27_16 | 308 | 2375912 | 7822199 | 949025 | 2376 | 38874 |

At 27_16, k=0, each of the eleven blocks gives 113680 pair
tests, 11368 diagonal tests and 4060 matching indices. The
tenfold factor applies to tests in this row. It does not apply
to the entire cell, or to the number of selected terms.

## Composition

For fixed i,m the matching j exists exactly when i≤m and
m−i≤N−w, and is then uniquely m−i. Thus both sums agree
termwise, including when N−w saturates. This proof uses no
positivity assumption on the weight. The script checks equality
of the resulting integer selector values for every cell matrix.
Substitution in cMat leaves yMat, the dot products and the
right side unchanged.

For q≥10 concatenating the four half-open ranges in the proposal
returns precisely 0 through q, including q. For q=8,9 use the
unsplit range. In the unique piece containing k, j=k−lo has
j<hi−lo and lo+j=k. Membership in List.range and List.all_eq_true
therefore yield the required row with arguments fl,u,b,q,cur,next,k.
Applying the same list lemma to all rows gives checkBlockStep with
arguments fl,q,u,b,cur,next. For a fixed cell set cur=valT b
and next=valT (b+1). Every one of the 176 block statements and
all 16 interval_cases joins match these substitutions.

The proposed radiusBlock body matches the original inner expression
after binder renaming and whitespace removal. In particular the
bound on m includes q−k and the table is evaluated at b+1. The
eleven certificates cover List.range 11, so List.all_eq_true
recovers checkCellRadii on the same arguments. Together with the
unchanged seed and root comparisons these give exactly the four
arguments of cellScalar_of_parts in order. All sixteen cellScalar_ok
targets, fullRadius references, fifteen scalarRootBound references
and 47 existing axiom probe names match. At 8_16 the guard 9≤k
is never true. Its original scalar0 argument is the constant zero
function and there is no scalarRootBound probe. Preserve that case.

The script checks existing source statements and proposed bodies.
Actual split files still require queue validation, axiom reports
and the independent memory gate for each piece and consumer.
