# Audit of WalkSmall2752 on the rounded upper path

Conditional pass for WQ at 019abcaef. In addition to the exact forward
and backward checks of that note, run python3 -I -B
docs/reduction/scripts/WalkSmallUpper2752.py. This uses the existing
positive upper evaluator after changing its single load-domain assertion
from 6 to 3. All internal guards remain enabled. The generator and
deck are shared with the previous Walk computations. The arithmetic
route differs from rounding the exact mass.

For output m,e, weight p/d and first deck K, check

    (n−1) D K d < 10^9 (m × 2^e) p ≤ n D K d.

The right inequality supplies the integer comparison, and the left
checks rounding of this upper value only. All three widths at each
load use (1,1). The same triples (5,1,1), (724,40,1), (18755,1081,9)
pass. SHA256 over lines of q followed by the three m,e pairs in decimal
with single spaces and LF is
814e2bc51c0b1d60a0c6083710cf59afacbbb3bac67b97a57010af836714b471.

At 275c88ebb joinedBound takes t alone. The two assumptions of
joined_eq_sum are 2 ≤ t.val and t.val ≤ 18. Both hold for t=2,3,4,
where sourceCuts reduces to settingsAt. Apply RetainWidthSplit.glue
with n equal to the triple sum under its 3 ≤ t.val+1 premise.
The three natural comparisons are 7 ≤ 350957700, 765 ≤ 54626071,
19845 ≤ 976935797. Cast and divide by the same positive denominator
before composing. Preserve widthTicks on q≥6 and extend it explicitly
on q=3,4,5. In particular the old lookup at index q−6 saturates and
cannot be used. The exact WalkSmall2752 WidthRows and source_joined
statements suffice. This checks the numerical bridge, conditional on
the new rows and the widened certificate interfaces. No Lean replay,
module-removal or CPU credit in this audit.

| Existing row | Stage | Owner | Evidence | Additional μG | Additional B | Additional s |
|---|---:|---|---|---:|---:|---:|
| WQ | 4 arithmetic review | astra-w17 | WalkSmallUpper2752 nine upper conversions and structural guard audit | 0 | 0 | 0 |
