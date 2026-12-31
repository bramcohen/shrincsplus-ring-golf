# All 28 rows of the retained list

At 275c88ebb the target for 6.1.4.1 is

    Joint2752.finalCertificate = true.

This is the paper proof from the grouped and refined Walk
evaluations. Use the source identifications in DirectGroupedTransfer,
SourceReview and WalkReceiptCorrection, including strict storage,
the signed input and tariff identities and the refined admission
polynomial. Use the reported full WalkBill replay in §7 of
[WalkBill](Uniform2754WorkerThreeWalkBill2752.md), not either
pilot. The calculation below independently checks every conversion
to a comparison at the installed threshold. It is not a kernel run.

## Exact Walk integer

Fix t with q=t.val+1≥6 and i : Fin 3. Set S=sourceCuts t,
(e,v)=S i t. In [LowBillPointwise](LowBillPointwise2752.md)
rewrite singleWalk by FixedUnit.content_score S t i. This gives
FixedUnit.total i q e v. The integer **before** conversion at
the end of the forward evaluation is the one required here.
A bound on an independently rounded physical price need not
imply the numerical inequality on this total.

Use Start, Ordinary, End, Direct, P, M and Z as defined in
[WalkReceiptCorrection](WalkReceiptCorrection2752.md).
For b from 1 through 7, FixedUnit.factor i q b = α_b.
Indeed the initial factor is one and the step multiplies by
advanceUnit u b q 1, the ratio of adjacent population units.
For arbitrary continuation F write F(a) for the value at a's
first bit and window with second bit true. The invariant is

    FixedUnit.mass i q e v b F = ∑ a, M_b(a) · F(a).

At b=1 both sides vanish by the guard at zero. In the step,
the continuation used on the previous mass is ordinaryStep.
By the induction hypothesis evaluate this continuation only
at states with second bit true, retaining the actual first bit.
Every ordinary edge and every start evaluates its successor
with second bit true as well. By expansion against
indicators the first summand is

    ∑ a, M_b(a) · ∑ z, Ordinary(b,a,z) · F(z).

In the ingress summand distribute the encoded young sum using
the strict storage test at b−1. Keep the original s for the
packed admission word, and start(young s) for the window.
The contribution is

    α_b · ∑ s, P_(b−1)(s) · ∑ z, Start(b,s,z) · F(z).

These are the scalar expansions of SourceReview at the same
q,u, cuts and ledger. Exchange the two finite sums in each,
retaining repetitions by addition. The coefficient of F(z)
is M_(b+1)(z). This proves the induction, including b=6.
At b=7 take F=terminal gridUnit i q false, exactly End.
Unfold numerator at p=0 in RetainPosition. Its terminal offset
is true, the two incoming bits false,false and the full start
is used. This adds α₇ times the P₆-weighted Direct sum.
It follows directly that FixedUnit.total = Z. No division by
a width weight and no claim about separately rounded stages
is involved.

## Numerical checks

Reproduce the grouped input as in
[DirectGroupedReplay](DirectGroupedReplay2752.md). Run

    python3 -I -B docs/reduction/scripts/LowBillAll2752.py "$grouped"

SHA256 for the 28 rows of t and active comparison data is
`8d15ab9906c149090429f7284266968c148364407075e85a001444beabf0415c`.
For the 23 Walk lines q followed by three mantissa and exponent
pairs, separated by single spaces with LF, it is
`b20fb2cce83d6295df547e8e61880cde51ffc0554468292db66ff9538f812f7c`.
The [checker](scripts/LowBillAll2752.py) uses every active row.

* For q=3 through 28 take N from the verified grouped lines.
  All 26 satisfy N ≤ floor(pairTicks[t] · 2^512 / 10^6).
  DirectGroupedTransfer gives directNat t · 2^512 ≤ N · directDen t
  after the nine numerator rewrites. Multiply the preceding
  bound by directDen t and compose.
* For q=6 through 19 the settingsAt dispatch at t=q−1 selects
  settingsq, read in width order by SixPrefix.settings. For
  q=20 through 28 the checker compares all 27 explicit pairs
  of cuts against those generated. SixPrefix.streams asserts
  every coefficient is strictly below 2^192 for each of
  the first six prescription vectors. The final vector is
  used directly. Retain those checks in input generation.
* For each of the 69 cells use Z≤m·2^e by the upward integer
  evaluation of WalkBill §§2–5. Check e≥0. With w the positive
  rational weight and L=2^192 deck(u,1,q), the comparison is

      m·2^e ≤ floor(widthTicks q i · L · w.den / (10^9 · w.num)).

  The quotient is exactly firstLimit by the weight and population
  identities, independently checked in AuditRetainNumerators at
  0e64869bb. The checker also repacks each triple of **upper**
  integers with the installed base. The actual integers need
  not equal those digits. Apply check_iff pointwise to the
  actual triple by transitivity, not monotonicity of digit
  extraction on arbitrary packed numbers.

Finally specialize finalSubset_iff to List.finRange 28.
At q=1,2 both implications are vacuous. At q=3,4,5 only
the direct one is active. At each of the remaining 23 loads
both were just supplied. This proves the required Boolean
from 26+69 comparisons. In particular at q=6 all three
widths and the direct comparison concern the **same** row.
Use final_sound only after this step. The input replay and
its upper proof are needed even when verification of the
comparison data alone is inexpensive.
