# Original-table certificate cost at 2,752 bytes

## 1. What can be ported

At b74acc6983 I find no numerical bound for
`ChainRim.directPrice (2^500) (fun _ q d => PackedRow.directWord q d)`.
The 2,754-line imports already supply the structural comparisons.
The audit used the exact occurrences of directWord, exactInvoice,
planInvoice, packedPrice and naturalRetain, then the consumers of
RowPlan.Ready and Checks under src. In particular:

* [Ages](../../src/Uniform2754ChainRimAges.lean) supplies validated
  and [Forecast](../../src/Uniform2754ChainRimForecast.lean)
  gives exactPrice. The ledger, mixed, owner and shift conclusions
  with directWord on the right, including
  [naturalRetain](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean),
  leave its price as a summand.
* [Invoice](../../src/Uniform2754ChainRimInvoice.lean) gives
  exactInvoice from Checks. It does not construct the RowPlans.
  [TenBudget](../../src/Uniform2754ChainRadiusProofTenBudget.lean)
  prices a different terminal deck and still leaves directPrice.
* The checks using [scheduled](../../src/Uniform2754ChainWarmProofInvoice.lean)
  specialize Adjusted.Checks to Temperature.joint. Their five
  common fields transfer. The two pooled inequalities still
  need proof. Late DP and incomplete D1 occurrences of packedPrice
  concern other accounts.

## 2. A closer alternative to evaluating directWord

There is an installed-policy offset route. Use W = sharedRaw.expand
with [sharedReady](../../src/Uniform2754ChainRimWarmMasks.lean).
Put X k q d = W.shifted q d. Apply
[Library.offsetValid](../../src/Uniform2754ChainRimOffsetLibrary.lean)
with that Ready proof. Its conclusion is exactly Adjusted.Direct
guide (fun _ => X) by unfolding. Apply
[Adjusted.retained and combinedPrice](../../src/Uniform2754ChainRimWarmSweep.lean)
at the natural deck with naturalChecked and H = 2^500. This gives

    Σ retainedAt ≤ Adjusted.directPrice H X
                   + dutyPrice (naturalDeck gridUnit) + 0.123.

Thus this route avoids Current and avoids any need to relate
the two **different** terminal state encodings. It proves the
same retain goal, not a bound on original directWord. The
comparison is now with Z k q d = Temperature.joint W q d
on exactly the same adjusted terminal states and library.
An alternative W is actualRaw.expand with
[menuVerified](../../src/Uniform2754ChainRimStack.lean), but the
existing shared plans use sharedRaw so keep that choice for reuse.

Here is the exact change to replay. Expand
[Library.cost](../../src/Uniform2754ChainRimDominates.lean)
and [menuCost](../../src/Uniform2754ChainRimWarmQuote.lean).
Both sum the same three regions with the same P and T
polynomials and the same cell from PackedRow.Adjusted.terminal.
In together the sole change is kernelCost in place of
Temperature.cost. For a fixed summand of
[kernelCost](../../src/Uniform2754ChainRimCross.lean) put

    n = ctx.dark − (D+s),   k = ctx.recent − hits − s,
    t = min k (ctx.dark − (ctx.common + ctx.extra)).

Use truncated natural differences. In the mix at this summand
the old list has k copies of fee 8 followed by n−k of fee 1.
The warm list has t copies of 8, k−t of 4 and n−k of 1 by
[WarmLift](../../src/Uniform2754ChainRimWarmLift.lean) and
[tiers](../../src/Uniform2754ChainRimWarmLabels.lean).
This also handles formal terms with k > n.

For an exact comparison take E to be forward shift on the
price sequence. By [mix](../../src/Uniform2754OrdinaryHistoryProbeSignedMix.lean)
a fee a acts by Fₐ = 1 + (a/2048)E. Induction on the list
gives the product of these commuting operators. Hence the
installed minus warm mix is exactly

    F₈^t F₁^(n−k) (F₈^(k−t) − F₄^(k−t)) price.

Only positive powers j of E in the parenthesis remain, with
coefficient choose(k−t,j)(8^j−4^j)/2048^j. Use zero immediately
for t=k. The factorial, descending factorial, block aggregate
and maskedCost are linear in the substituted kernel value with
the other data fixed. This follows by distributing each finite
sum and scalar product in their definitions. Thus the difference
can be evaluated with the same menu coefficients. At the last
step use the actual difference of the two positive parts, or
bound max(0,x)−max(0,y) by max(0,x−y), which follows by cases
on the signs. Carry that bound through the nonnegative scan
weights. The seven prefix recursions use the same pairedStep,
so the signed recurrence in the retain route applies verbatim
with both base functions adjusted. The required aggregate
excess over the 958.914184783 warm allowance is at most
369.371911553 given the 103.713903664 terminal allowance.
This test remains open. A factor two on each changed fee does
not imply a factor two on the whole product.

## 3. Size of a literal original-table check

The [counter](scripts/RetainCost2752.py) counts the work of
checking one pooled value per sound base state, without
pruning zero coefficients or caching the inner calls. It is
a cost model for the literal sums, not a lower bound on a
compressed certificate. It counts no work inside the bill.

| Load | Base states across widths and digits | Terminal word calls |
|---:|---:|---:|
| 3 | 1,152 | 8,431,200 |
| 10 | 59,532 | 106,641,550,080 |
| 20 | 781,452 | 106,618,492,094,400 |
| 28 | 2,835,852 | 3,904,942,012,401,600 |
| 3–28 | 17,923,932 | 11,349,556,590,028,320 |

For each width and digit choose the subset of marked ages
among three. Subtract one from each selected age's population.
The remaining four counts sum to at most q minus that subset's
size. Stars and bars gives Σᵢ choose(3,i) choose(q−i+4,4)
for i up to min(3,q). This uses exactly
[Sound](../../src/Uniform2754ChainRimGuard.lean).

For the two scans count activations a,b at steps seven and
eight, both below 26. Age one can activate only at eight,
age two at either. Each has one unmarked choice plus one
choice per nonempty class containing its mark, including the
remainder. Age three and old are combined at eight by
[Counts.advance](../../src/Uniform2754OrdinaryHistoryProbePickBandsCohorts.lean).
For a first activations from their union and b+r left, split
a between age three and old and likewise b+r. These give
(a+1)(b+r+1) unmarked choices, a(b+r+1) with a selected
age-three mark and (a+1)(b+r) with a surviving one. At eight
this surviving mark has aged out. Multiply these independent
counts and sum over population splits. With h = lit+a for
the total first activations, each j from 0 to h admits two
tags and j+b+1 final live counts. Their sum is (h+1)(h+2b+2).
Both tags are counted even at a zero coefficient. The 15
nonempty first masks partition by least bit. There are 16
second masks and three widths. The script checks this calculation
against direct nested loops through load five.

Even a single 16-bit index per base state would occupy
35,847,864 bytes, exceeding 32 MiB before any proof or other
module. A literal ten-hour run would need over 315 billion
terminal visits per second. These figures exclude the seven
rolls. They rule out that storage layout and make direct
expansion unattractive. They do not estimate the time of a
kernel proof using shared formulas. Prefer a proof by grouped
coefficients using the offset library above, testing the
installed fee correction before generating large certificates.
