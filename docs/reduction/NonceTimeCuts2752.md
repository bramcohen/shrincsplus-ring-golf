# Structural cuts for the first ten CPU costs

These address TR1 in NonceTimeRank2752 at da60e4f09. Each row
is a design or sensitivity, with zero measured savings booked.
The time column is a change in CPU seconds under the assumptions
below. Zero denotes no modeled credit. T1, T2, T3, T4, T6 and T8
point to earlier work. They must not be added to those earlier rows.
All retain the existing μG purchases of their respective parents.

| ID | Rank and change | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---|---:|---|---|---|---:|---:|---:|
| W22.T1 | 1 G2 pack rate walks | 2 | astra-w22 | high | 11.7.11 and ReaderFrontWalk2752 7fe44e27b | 0 | +90000 | −2600 if two full passes |
| W22.T2 | 2 contracts in PC | 2 | astra-w22 | high | 11.7.9 and ReaderWidth2752 065cbb50c | 0 | −46320 for all PC | −3616.17 |
| W22.T3 | 3 weighted terms in PC | 2 | astra-w22 | high | 11.7.9 and ReaderCombined2752 0b121828e | 0 | included T2 | −2617.92 |
| W22.T4 | 4 align D16 ends | 2 | astra-w22 | high | AreaSweepSuffix2752 ad45702b1 and pilot below | 0 | +24000 | −804.84 |
| W22.T5 | 5 share opposite sign axes | 3 | astra-w22 | med | Signed fold below | 0 | +12000 | 0 |
| W22.T6 | 6 scalar paired suffix | 3 | astra-w22 | high | ScalarSuffix2752 6263f64d0 and ScalarWords2752 | 0 | included in scalar plan | 0 |
| W22.T7 | 7 derive cross from margin | 3 | astra-w22 | med | Triangle implication below | 0 | +6000 | 0 |
| W22.T8 | 8 offers in PC | 2 | astra-w22 | high | 11.7.9 and ReaderOffer2752 at 0b121828e | 0 | included T2 | −2936.60 |
| W22.T9 | 9 change residual bundle cap to 20 | 2 | astra-w22 | high | TR1 launch model | 0 | 0 credited | −1532.16 |
| W22.T10 | 10 absorb two maxima | 3 | astra-w22 | med | Interior fold below | 0 | +8000 | −852.97 sensitivity |

The three positive new byte prices are proof allowances. Run
`python3 -I -B docs/reduction/scripts/NonceTimeCuts2752.py` with
source pin b8ee8499f. Output SHA256
`088e6b35462c63635b7e07e906f1d31e2e39c9e42ffdb440a275e4d7c545df32`.
This checks integer pilots, no Lean. Kernel time and memory
remain open for every replacement.

## T5 · both late axes in one signed traversal

Use LateDirectBankSums at the pin in the namespace
Uniform2754.LateProduct.Fast.Bank.Sums. Fix u,b,d and i. In
boundPair the radix R is budget u b d (28−d) i plus one, independent
of the output flag o. The common scale T is R^29. For each point
(c,x,y,z,w) from points b put

    H := c * applyPrice u b d R T (28-d) i false x y z w

in integers. Accumulate a pair (A,B), adding H to A for every point
and subtracting H from B only if w ≤ FastRows.cap b. Return
(A.toNat,B.toNat). The exact target for arbitrary scales is

    theorem axis_pair (u b d R T L : Nat) (i : Bool) :
      let xs := points b
      let H := applyPrice u b d R T L i false
      fast u b d R T L i true =
        (wrap (fun x y z w =>
          if w ≤ FastRows.cap b then -(H x y z w) else 0) xs).toNat

In PairLite.signAxis, when w is within the cap the two signs
are −1 and +1. Otherwise they are +1 and zero. Only z₀ of
fastTariff contains o. The formula expand is Z times an expression
independent of o. Its early exit at Z=0 gives the same value by
zero multiplication. Likewise applyPrice is the signed tariff
times the same geometric sum, even when the tariff vanishes.
Thus the true summand is precisely the indicated masked negation.
Induct on the list in wrap, adding c times this identity. The
simultaneous accumulator projects to the two signed sums by the
same induction with arbitrary initial pair. Apply toNat only after
the full fold. For example (−2)+3 truncated after summation is
1, while truncating each summand gives 3. Use the two natural
results with unchanged read, check, all flags, positions and
bounds. Force evaluation of the pair once inside the check of
both flags. Two independent reductions could erase the advantage.

The script expands the 16 coordinate choices per alphabet word
of Alias29PinAllCore.projectAll. No coordinate exceeds 9, so
the decimal position is unique and every coefficient is below
65536. The nonzero points and those with w within cap are
1187/856, 2338/1722 and 1974/1451 for second, middle and last.
Thirteen signed tests per alphabet agree. The traversal saves
one list walk and one set of axis calls per flag pair. The
within-cap shares of potential nonzero work across both old
flags are 41.90%, 42.41% and 42.36%. Further zeros and kernel
sharing can change the time substantially. LateDirectRateCache
reports 2489.11 elapsed seconds for five pooled families. The
last two alone cost 1853.93 elapsed. Test them first. Do not
scale all 6000 CPU s by the point ratio.

## T10 · six products in the interior advance

For a,b,t,l,r natural define

    def tri (a b t l r : Nat) : Nat :=
      if r ≤ l then (a+t)*l + b*r else a*l + (b+t)*r

    theorem tri_eq (a b t l r : Nat) :
      tri a b t l r = a*l + b*r + t*max l r

In the first case use max_eq_left, in the second max_eq_right
by le_of_not_ge. Distribute and commute the two final summands
as needed. Apply this with (x,y,z) and the first child coordinates
for new, once with (a,b,t) at the first coordinates and once at
the second. Share new in both outputs. Cache the first comparison
for its two uses. Keep a separate comparison at the second
coordinates. The orders can disagree even for (5,0) and (4,4).
For either initial accumulator this gives exactly the old fold
step of Uniform2752InteriorBandValue.advRow. Induct on the row,
then rewrite each advance before rounding or mixing. Keep at0
and the missing-child convention unchanged. The resulting value
is identical for every flag, matrix and continuation.

The pilot exhausts 100000 small tuples. On the dense count of
LowBillDimensions2752 at 0c7ff8993 this removes 3·42648496 =
127945488 coefficient products. At 10 μs per product this is
1279.45 s gross. Charge the cost of one product per entry for
extra work to get 852.97 s. At two equivalent products the saving
is 426.48 s and at three it disappears. This is a sensitivity
against the dense recurrence. Recount visits after B, sparse
folds or sharing and withhold the amount if already absorbed.
The identity works with zero coefficients. A sparse implementation
may find a zero branch cheaper than an extra addition.

## T7 · avoid a second tail check

Use Uniform2754RimArithmeticEndCross and Uniform2754RimArithmeticMargin
at c62a59a2c on the same ledger. On every c+h ≤ 78 with h ≥ 3,
marginSound supplies (z·R+d)·b ≤ a·d·R for R=2^58 and the
same d=paddedDen 78 h. Then z·b·R ≤ (z·R+d)·b by nonnegativity.
Cancel R>0. Thus check crossRow only at the first min(3,79−c)
columns of each row. Together with marginSound this gives the
original crossSound conclusion by cases on h. For consumers
requiring the Boolean result itself, also keep the three list
length checks. Induct on the tested length using the pointwise
inequalities at index zero and at successors with d multiplied
by 256. A missing head gives false in the old checker, so the
length hypotheses matter.

This leaves 234 of 3160 direct inequalities. On the zeroed ledger
of RimSupport2752 0a584f5b2 simplify another 2749 **margin**
inequalities to b ≤ a·R by cancelling d>0. Retain the other
177 tail tests and every exact consumer on its prescribed support.
One can use a reduced test even if the old margin Boolean is
requested, by the same length induction and positivity of
paddedDen. This addresses only the completed-34 route. The
5763.87 donor estimate is for the entire rim family and supplies
no measured split between this check and other work.

## Remaining designs and compatibility

* T1 uses the 20 rates of W19.09 together before the maxima.
  Group by the scalar loop's k and project each field after summing
  its unrounded parts in the original order. At each h sum the
  required columns before taking the maximum. Keep independent
  triple work. The rate pilot and the 612 cases at 33f612f59
  justify testing the shared arithmetic. Verify exactly which
  H221 passes remain before taking any savings. A single full
  pass buys at most the modeled 1300 s. Do not also deduct W19.05.
* T2, T3 and T8 form one package. Share paired continuations
  only after proving pairedRaw. Contract seven states at a time,
  validating the projections. Sum equal integer weights on the
  Fuse keys before division, retaining the dense flat component
  even for a zero shift polynomial. At fixed K=k+x+y reuse the
  canonical schedule, filtering by k+index≤8 before charging.
  Keep the local pay and original order. Relative to TR1 the
  adjusted counts are 77246·65462/64080 contracts,
  1324128·62480/62208 terms and 89283 offers at half cost.
  With the guard reduction, replace PB once by PC at 30452.08.
  No second Fuse, stride or metadata saving is warranted.
* T4 partitions the D16 anchors from the end. The first group
  gets the remainder, every later group 20 anchors. For all
  lengths 9–36 the pilot verifies the same floor anchor at
  every y and at most 15216 rows on both sides. Against the
  17536 regular rows, 56 lanes at 180/29056 CPU s per row give
  804.8458 s saved before sparse reads. This applies only to
  the old 56-lane sensitivity. On the mixed 60 use 11.7.16
  instead, costing 8127.552 total. Do not subtract T4 there.
* T6 reuse the width-16 steps at b=5 through 10 and seed 11
  for loads 12–25 by pairedBlock. This removes duplicate work
  on 1638 step indices plus 273 seeds, retaining the independent
  transition out of block 4. Keep both root tests. Split long
  surviving decisions at the old cuts to protect memory. This
  buys time only if the shared proof is applied instead of
  repeating the reduction. A missing C timing is still needed.
* T9 retain the first 117 signer windows. For the other two
  populations split a dependency order into consecutive groups
  of at most 20 with private sections. Contraction of intervals
  preserves the order. The model assumes 375+25 such groups.
  Split at cross-population dependencies and high peaks. Subtract
  5.76 s of saving per additional launch. This is a target,
  not a validated order or memory schedule.

Even with PC, T4, T9 and the T10 sensitivity, TR1 still needs
about 12045 CPU seconds of cuts before omissions. Taking all
2600 s of T1 would still leave about 9445 s. Prioritize measuring
the PB components, checking H221 overlap, then the pooled late
and interior changes. A queue pilot must include the paired
consumer, prior declaration and peak. These are paper designs.
