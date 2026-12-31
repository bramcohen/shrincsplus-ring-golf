# Recover time without increasing any mixed area cap

Start from A60. For each lane let d be the original spacing,
n=2049−L and W=2d. In each consecutive group of W stops starting
at zero, independently choose spacing d, 2d or d/2 (codes 0,1,2).
Clip the last group to n. Use the same code on both sides at the
same stop. Since all choices divide W, the anchor of y at chosen
spacing u is still y/u*u. Set len y=L+u−1. The anchor belongs to
the same group so determines u. Hence AreaAnchor2752 applies
pointwise, with a single table per side per anchor and the
appropriate static checks for each of the three lengths. In
particular FL and FR still depend only on the anchor. All costs
and prefix reads within this table use this one length, even
when computing earlier rows. Thus both outputs at y equal the
corresponding outputs from the **uniform** u computation.
Only the selected tables are needed in the kernel.

## Finding a witness

Let k=ceil(n/W). Write n=(k−1)W+r with 1≤r≤W. If y=iW+t,
the group of n−1−y is k−1−i for t<r and k−2−i otherwise.
Thus the two groups coincide or are neighbors in the order

    k−1, 0, k−2, 1, k−3, 2, …

Indeed the adjacent pairs alternate sums k−1 and k−2 and
exhaust the distinct pairs of each sum. Assign each product to
the later position, making a table P_j(a,b) on the preceding
and current codes. For equal groups use b twice. Let G_j(b)
be time saved by the chosen width. Relative to d, merging
removes the sweep ending at the midpoint and halving adds
sweeps ending at the quarter and three-quarter positions.
Only interior cuts count. This is exact for the A60 time model
because the row and live-read counts depend only on the end.

For nonnegative integers A,B minimize B times the bill minus
A times the saving. Initialize three scores to zero. Replace
score b at j by the minimum over a of

    old a + B P_j(a,b) − A G_j(b).

Induction on j holds since the next interaction uses just b.
Track bills, savings and packed choices along the minimizing
path. Try the two pure objectives and then the slope between
the best bracketing points until there is no interior saving.
This finds feasible candidates without claiming a constrained
optimum. Recompute the full reflected dot for every candidate
and accept only a bill at most the reference. Consequently the
old LaneFact cap remains valid by transitivity. No historical
price approximation enters the comparison.

## Replay and cost

Run python3 -I -B docs/reduction/scripts/AreaMerge2752.py with
the AreaStride2752 executable. SHA256 of stdout
92e7cf86903400b9da521010a97aedb5220813d69c46b772a193f959cb15e331.
All sixty comparisons passed. The last column packs codes in
two bits each, first group least significant. Reserve 4000 B
for the 3448 characters of literals and delimiters, 12000 for
anchor lookup and 14000 for variable coverage and checks.

Gross savings are 246.621728 s at lengths 7–8, 225.520820 at
9–16 and 441.794222 at 17–36. Allow two extra static tables per
lane at 2 CPU s each, giving 673.936770 s net. At 4 s each the
full saving becomes 433.936770 s. Both time and source costs
are unmeasured. The short-only variant keeps the same source
reserve. Use only one option, in place of AS or AN on those
lanes. Arithmetic evidence is stage 4. Lean remains open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.5 W17.AM | 2 | astra-w17 | AreaMerge2752 after A60 | 0 | +30000 | −673.936770 |
| 11.6.5 W17.AM4 | 2 | astra-w17 | AreaMerge2752 short only after A60 | 0 | +30000 | −230.621728 |
