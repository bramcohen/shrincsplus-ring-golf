# Retain without Current at 2,752 bytes (Fold F=1432 only)

The numerical cap here is for the Fold split only. For a different
pre-fee F subtract the same terminal 103.713903664 to get the
direct cap, then the same warm 958.914184783 to get the sufficient
difference allowance. This arithmetic also applies to the
[installed offset comparison](RetainCost2752.md).

| F | Direct cap | Difference allowance |
|---:|---:|---:|
| 1064.02 | 960.306096336 | 1.391911553 |
| 1154.15 | 1050.436096336 | 91.521911553 |
| 1432 | 1328.286096336 | 369.371911553 |

## 1. Statement

Use [Radius.naturalRetain](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean)
at unit 2^500. Let Y k q d = PhysicalSum.ChainRim.PackedRow.directWord q d.
Sufficient numerical inputs in µG are

    directPrice (2^500) Y ≤ 1328.286
    dutyPrice (naturalDeck gridUnit) ≤ 103.714.

Then the sum of retainedAt over Fin 26 is at most 1432 + 123/1000.
The natural deck already has Due by naturalChecked. This is the
retain field itself. It requires neither Current nor an estimate
of the posted table. The numerical inputs remain obligations.

Here directPrice is [ChainRim.directPrice](../../src/Uniform2754ChainRimForecast.lean)
on the original Tables. The repaired warm witnesses estimate a
different price on Offset.Tables. They cannot supply the first
inequality without a comparison. With the sharper terminal cap
103.713903664, the exact direct allowance is 1328.286096336.

## 2. Which names are different

Below use ChainRim for the namespace under
Seam.PhysicalSum.Bands.Cohorts, and PackedRow for
Seam.PhysicalSum.ChainRim.PackedRow. Use Adjusted under the
former unless explicitly qualified.

* The original Y comes from [Ages](../../src/Uniform2754ChainRimAges.lean).
  PackedRow.validated supplies its Direct proof. The route is
  retained, combinedPrice, exactPrice, naturalRetain. At the last
  step [naturalChecked](../../src/Uniform2754ChainRadiusProofJointShiftDeck.lean)
  applies to the same guide at gridUnit. All these statements
  are independent of Temperature.Current.
* Write Z for the offset table with word
  Temperature.joint sharedRaw.expand q d. Its cost is
  Adjusted.directPrice. In particular the word has two additional
  coordinates at **each** of the two stages. Even
  PackedRow.Adjusted.directWord has this different signature.
  The adjusted plan bound and validity for physical histories
  are separate propositions. The former can be used numerically
  without the latter.
* [Current](../../src/Uniform2754ChainRimWarmIdle.lean) quantifies
  over all statuses. At v = .released 6 1 1 false the release
  time is 26 and 26+11 > 36. The status is non-live by
  [Status.live](../../src/Alias29ContactsPairStatus.lean).
  At true, [pairRate](../../src/Uniform2754OrdinaryHistoryDrawPrecise.lean)
  with both tickets absent gives 8/2048 by
  [endUnits](../../src/Alias29PinEndRate.lean), whereas
  [Warm.units](../../src/Uniform2754ChainRimWarmCore.lean) gives
  4/2048. Thus Current is false on this branch. The installation
  described in WarmCharge §3 would change the first expression.
  No reachability premise is part of Current.

## 3. A direct certificate independent of the warm witnesses

Set H = 2^500, A u = lanes shelf H u and
D = finalLane HistU16B8N1.catalogue H. For each k : Fin 3,
q = 3,…,28 and d : Fin 4 supply a
[RowPlan](../../src/Uniform2754ChainRimSweep.lean) W k q d with

    (W k q d).Ready (Event.width k) 26 q (A (Event.width k)) D d
      (PackedRow.directWord q d).

This is 312 row plans. Fill unused q arbitrarily. The seven
fields are wildNN, majorNN, safe, baseAll, baseKept, rollAll
and rollKept. At both base fields use the original pooled value
of [Action](../../src/Uniform2754ChainRimAction.lean), including
the max with zero inside close. Require numbers P i, i : Fin 28,
zero at indices 0 and 1, with

    10^6 · ∑ k, Load.commonPrice k i · planRate W k i ≤ P i
    ∑ i, P i ≤ 1328.286096336.

The first two indices have zero planRate by definition. The order
of the k and i sums can be exchanged because they are finite.
Thus the first sum over i gives tableCost (planRate W) · 10^6.
Apply [planLimit](../../src/Uniform2754ChainRimInvoice.lean)
to these Ready proofs, exactly Checks W H Y by unfolding.
This proves the sharp direct allowance in §1. Alternatively
exactInvoice with naturalChecked yields the retained inequality
directly. This route requires no load witness for Z. It does
require a price for Y even at load three.

## 4. Reusing load witnesses without assuming Current

There is a smaller comparison to try before building new plans.
It has a zero-defect version and a version allowing slack.

### Five fields already coincide

Take the per-load prices P of [Warm charge](WarmCharge2752.md)
in µG. Require Tight.Witness H i (P i) for q = i.val+1 from
4 through 28. Supply q = 3 by [loadThree](../../src/Uniform2754ChainWarmProofQ3.lean)
at 147525/10^9. Use [glue](../../src/Uniform2754ChainWarmProofRows.lean)
and [scheduled, covers, total](../../src/Uniform2754ChainWarmProofInvoice.lean).
This gives one W with Adjusted.Checks W H Z and

    tableCost (planRate W) · 10^6 ≤ ∑ i, P i = 958.914184783.

Indeed the glued policy reads the chosen local policy at q,
the small rates vanish, and total exchanges the two sums.
These steps have no Current argument. The hypotheses refer
to the actual prices of those plans. Arithmetic on the list
of P alone does not prove the witnesses.

Compare [Adjusted.Ready](../../src/Uniform2754ChainRimWarmSweep.lean)
with RowPlan.Ready. Both use the same RowPlan type. The first
three and last two fields have identical types. Thus one
sufficient extra test for each row is just

    pooledY s ≤ W.wild 0 s.base.lit                       for Sound s q
    pooledY s ≤ W.quoted 0 s             for Sound s q with W.keep 0 s.

Here and below W in a row expression denotes W k q d. These
are baseAll and baseKept on Y. Copy the five common fields
and apply §3. Neither an order between the two word functions
nor equality of the two physical guide checks is required.

### Allowing a signed difference at the base

For a fixed k,q,d put u = Event.width k. Denote by Bᵧ and B𝓏
the original and adjusted pooled functions at u,26,q,d,A u,D
and the respective words. For p = 0,…,6 define

    Tₚ(F)(s) = pairedStep s q 26 (current u (index p))
                 (A u (index p) ∅ s.base.lit)
                 (fun j n t c z => F (s.step j n t c z)).

Both [sweep recursions](../../src/Uniform2754ChainRimOffsetAction.lean)
use exactly this original ChainRim.pairedStep at successors.
Only the zero case differs. Tₚ is linear over the rationals.
Expand pairedStep, then planned, dualScan and scan. Every term
is a fixed scalar times one continuation value, with the
n ≥ 26 branch zero. Finite distributivity gives additivity
and homogeneity, even for signed values. On sound states Tₚ
preserves order of functions ordered on sound states by
pairedOrder in ChainRimSweep. Its Accounts hypothesis is
ledger allRanks HistU16B8N1.checked applied at H > 0 and
q ≤ 28. The index is at most six.

Supply rational functions e₀,…,e₇ on Marked, separately at
each row. The sufficient tests, only for Sound s q, are

    Bᵧ(s) − B𝓏(s) ≤ e₀(s),
    Tₚ(eₚ)(s) ≤ eₚ₊₁(s)                  for 0 ≤ p < 7.

Subtract the two sweep recursions. By linearity their difference
at p+1 is Tₚ applied to the difference at p. The tests and
pairedOrder therefore prove by induction that eₚ bounds the
difference for every sound state. Choosing equality in both
tests is exact. In particular e₀ may be negative. Take the
difference **after** the two pooled computations, since their
internal max operations need not commute with subtraction.

Define r(k,q,d,0) = 0 and for 1 ≤ j ≤ q take r(k,q,d,j)
equal to e₇ on the initial marked state with lit j and all
other counts zero. This state is sound. Use zero outside the
range. For i with q = i.val+1 ≥ 3 put

    Δ i = 10^6 ∑ k, Load.commonPrice k i ·
             ∑ d, Load.unitCap k · rootMix (Event.width k) q (r k q d).

Set Δ to zero on the two smaller loads. RootMix is linear
with nonnegative binomial weights by [its definition](../../src/Uniform2754OrdinaryHistoryProbePickBandsWell.lean).
At root zero both entries are zero. At every other root use
the induction. Multiply by the nonnegative unit caps and
apply tableMono to the comparison with the sum of the adjusted
rate and the correction rate. Expanding tableCost distributes
over this sum. Consequently

    directPrice H Y ≤ Adjusted.directPrice H Z + ∑ i, Δ i
                    ≤ 958.914184783 + ∑ i, Δ i.

The second step uses Adjusted.planLimit with covers. No
comparison of the initial histories with the repaired model
has entered. With the terminal cap below it now suffices that

    ∑ i, Δ i ≤ 369.371911553.

This is an **open numerical test**. Equality recursion computes
the exact price difference, but an upper bound on Z and an
upper bound on Y cannot be subtracted to certify it. If the
rounded 958.920 and 103.714 are used, reduce the allowance
to 369.366. The two-base-field test above can succeed even
when some Bᵧ exceeds B𝓏, because the plans may overpay.

## 5. Natural terminal and final substitution

Use [measuredBound](../../src/Uniform2754ChainRadiusProofJointShiftJoined.lean)
and sum [Radius.Reuse.Later.joinedBound](../../src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean).
It remains to supply, for q = 3,…,28,

    Radius.Reuse.Later.joined (q−1) ≤ U(q)/10^9.

Here U is the walk upper sum of [Retained terminal §6](RetainedTerminal2752.md).
Through 19 the left side is the sum of eight subtotals at the
specified grid and settings. From 20 through 28 it is measured,
requiring the Check and Ready identifications there. The walk
program, ranks and books must represent these same terms.
The two smaller loads vanish by forwardRate. Thus the terminal
price is at most 103713903664/10^9 given those certificates.
No comparison to chargedDeck or rowCharge is needed.

Finally naturalRetain bounds the desired sum by the two prices
plus 123/1000. In billionths before that fee the sharp version
of §4 gives

    958914184783 + 369371911553 + 103713903664 = 1432000000000.

The fee is external to F. For the original plans of §3 use
1328286096336 in place of the first two summands. This proves
the conditional retain field for the 2,752 budget. The
remaining numerical tasks are either the original row prices
and readiness of §3, or the warm witnesses and one of the
two comparisons of §4, together with the natural walk bounds
in both cases. Due and Current are not on this task list.
