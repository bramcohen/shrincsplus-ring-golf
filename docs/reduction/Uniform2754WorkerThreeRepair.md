# One physical repair price for both ordinary columns

**At K = 5713 the scaled repair price is at most
9,622.938094936 µG** using the three paid terminal bounds.
The full natural-deck calculation gives **9,620.964522153 µG**.
Both fit 9,712. There is also a shorter numerical target for
[the 10,375 allowance](Uniform2754WorkerThreeMachineReader.md#6-the-numerical-inputs-for-the-leaf). It permits **1,590 µG for the warm and
terminal sum**, before the 0.123 surcharge.

This is a paper implication at `c0f31049`. It uses the row
comparison of [Local four](Uniform2754WorkerThreeLocalFour.md), the numerical witnesses and
walk estimates of §2, and the two date bounds of §3. These
are inputs to the proof, with their original data and
calculation conditions. The combined Lean proof and the
missing generated inputs are still open. In particular
this argument does not supply `Current` or change the
no-ticket branch of the installed rate.

### Conditional on

* **Direct bands.** Use [the direct comparison](Uniform2754WorkerThreeLocalFour.md#4-direct-bands-use-the-second-bound) at W, i.e.
  [PlainChecks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimOffsetMatrix.lean#L86-L94) for the second bound `netComputed1` on
  j.val < 3, or directly for [localFour](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752LocalFourCost.lean#L40-L46). This is a paper
  step at the pin. [jointValid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmLibrary.lean#L51-L56) takes [Current](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmIdle.lean#L23-L25) and hence
  cannot supply this step for the installed [pairRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L19).
* **Warm sum w.** Use the 26 numerical [Tight.Witness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofRows.lean#L22-L29)
  inequalities at the prices in [the 26 stated witnesses](Uniform2754WorkerThreeFourReceipt.md),
  with the data equalities in §2.3 below. In particular
  [loadFiveTight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofFiveTightPrice.lean#L213-L214), [loadEight](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofTraceLagHornerMenuQ8Load.lean#L94-L96), [L9.load9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofTraceLagHornerAnyQ9Load.lean#L127-L129) and
  [WarmTail.allRemaining](https://github.com/bramcohen/shrincsplus-ring-golf/blob/1ecf9bd5f05e00d09c48de9f48f07e205d7d12d0/src/Uniform2754ChainWarmProofCompleteWarm.lean#L50-L54) are from `1ecf9bd5`. The two
  single indices for loads 5 and 9 are 4 and 8. The tail
  has indices 9–27. At the integration pin [loadEightVia](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofTraceLagHornerMenuQ8Total.lean#L80-L89)
  still needs its groups, `Good`, bills, subtotal bounds
  and final price. The `payable` statements in
  [TraceFrameQ8](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofTraceFrameQ8.lean#L68-L75) through [TraceFrameQ19](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofTraceFrameQ19.lean#L68-L75) need fees bounding
  both the live and wild rows, and bounds on the table
  amounts. These conditional statements alone do not
  provide the numerical inequalities.
* **Terminal sum t.** The [walk bounds](Uniform2754WorkerThreeLastWalk.md#3-adding-the-prices) require the
  numerical value or an upper bound on the sum of eight
  subtotals at loads 6–19, and on `measured` itself at
  loads 20–28. The logs support these paper bounds. The
  reductions already in Lean and the two choices at
  loads 3–5 are separated in §2.2.

## 1. Identify the rate before bounding it

Use A = ∅ in [the three StoreUAC tables](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752FinalPProductAssemblyStoreC.lean#L21-L36). For **every** k,i
the mean and regular entries then have the form

    repairRate k i + Load.unitCap k * root k i.

Here root is respectively `meanRoot` or `feeRoot`. The
diagonal entry has no repair term. By [tablePlus](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Alias29ContactsBill.lean#L38-L40) each
of the first two table costs therefore has the same
summand [tableCost repairRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Alias29ContactsBill.lean#L10-L14). This works for scalar
and Product cells in any combination. There is no
conditioning on the choice at a cell.

Put n = i.val+1. The summand averages `additional k`
over the original `Bucket n`. By [rateSplit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Alias29ContactsOccurrence.lean#L9-L16) it uses
`shallow` once and `deepAt j` once for j from 0 to 43.
Thus by [lowSplit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Alias29Balance.lean#L10-L16) and [actual_split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754FinalOccurrence21.lean#L7-L24),

    tableCost repairRate
      = smallBill pairedRate + smallBill deepRate,
    smallBill deepRate = tableCost actualFour + tableCost otherLayers.

In particular no `directHit` occurs here. The scaling,
the division by 10⁶ and the other summands in the columns
will be dealt with after the split.

Here is the index partition for the second equality. Each
count includes all three widths and the indicated loads.
It classifies **summands**, without asserting disjointness
of two arbitrary events.

| Dates j | Loads n | Count | Charge |
|---|---|---:|---|
| All | 1–2 | 264 | Zero by [the tiny-load step](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754FinalOccurrence21.lean#L16-L20) |
| 1–27 | 3 | 81 | At most zero by [Physical.tiny](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainPhysicalInvoice.lean#L14-L22) |
| 0 | 3–28 | 78 | At most 9.199 µG in total |
| 1–27 | 4–28 | 2,025 | Interior |
| 28–31 | 3–28 | 312 | Four retained layers |
| 32–43 | 3–28 | 936 | Late |

The counts sum to 3·28·44. At date zero and the late
dates use [edgeSplit and edgeBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OutsideTripleEdgePrice.lean#L78-L109), and on the interior
use [the serving rule](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimPostLagLoad.lean#L14-L21) with [inRange](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OrdinaryHistorySplitThree.lean#L30). The index sets for
`actualFour` and `otherLayers` are already separated by
[actual_split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754FinalOccurrence21.lean#L7-L24).

## 2. Use the same physical histories on the four dates

Fix `PhysicalSum.ChainRim.guide`, W = `sharedRaw.expand`,
U = 2^500 and E = `naturalDeck gridUnit`, where
[gridUnit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointOwnerGrid22.lean#L30) = 1000000·2^320. Put

    Y = fun _ q d => Temperature.joint W q d,
    w ≥ Adjusted.directPrice U Y,
    t ≥ dutyPrice E.

These are unscaled µG. The index of `retainedAt`
runs over **loads** 3–28 via i.val+3. Each of its entries
includes the four dates 28+d.val with their physical
occurrence costs and common weights. We claim

    ∑ i : Fin 26, retainedAt i ≤ w + t + 0.123.                       (1)

### 2.1 The one row used at every band

Use C = [localFour](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752LocalFourCost.lean#L40-L46) guide. It takes the minimum **after**
each full row has been priced. Supply both bounds on the
same averaged row by [averaged_localFour_full](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752LocalFourLedger.lean#L32-L34). The
second bound changes the estimate for an idle label.
It leaves the sampled histories, choices, signed score
and links used to form that row intact.

Apply [collectBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OrdinaryHistoryProbePickBandsFinal.lean#L30-L45) to C with cut 26. On the first three
bands take [the direct comparison](Uniform2754WorkerThreeLocalFour.md#4-direct-bands-use-the-second-bound) at W, with
[sharedReady](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmMasks.lean#L64-L76). This uses the right inequality
`localFour ≤ netComputed1` at each row. On all other
bands take [localFour_bill_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752LocalFourMono.lean#L111-L128) and then [lossBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimLoss.lean#L91-L100) and
[splitLoss](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimLedger.lean#L34-L43) at [naturalChecked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointShiftDeck.lean#L42-L53). These use the left
inequality with the installed `netComputed`. Thus
[the band sum](Uniform2754WorkerThreeLocalFour.md#6-sum-once) gives

    10⁶ · tableCost (posted C 26)
      ≤ ∑ j, Adjusted.amount (fun _ => Y) E j
      ≤ w + t.

For the last inequality unfold [retainedPrice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmSweep.lean#L111-L115) in
[combinedPrice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmSweep.lean#L136-L146) and cancel 123/1000 on both sides.
Now use [localFour26](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752LocalFourLedger.lean#L66-L74) with x = w + t. By [retained_exact](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754FinalLoads21.lean#L9-L25)
this gives (1). In particular we have paid 123/1000
once. This is a bound on the physical retained sum.
The old [ReceiptCut](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752Receipt.lean#L112-L118) would instead ask for a bound on
`posted (netComputed guide) 26` over **all** bands.
An upper bound on the minimum cannot supply that field.
We apply `lowBill` directly in §3.

### 2.2 Numerical inputs for that row

For w take any 26 [Tight.Witness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofRows.lean#L22-L29) proofs at U, with
respective prices pᵢ for loads 3–28. Set p₀ = p₁ = 0.
[Tight.glue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofRows.lean#L31-L50) uses the policy for its own load at that
load. Use [covers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofInvoice.lean#L34-L39) on this single policy and [planLimit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmSweep.lean#L149-L154)
to bound the direct price. By [the sum by load](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofInvoice.lean#L41-L47) and the
two zero entries of [planRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimSweep.lean#L130-L136), w = ∑ pᵢ suffices.

In particular take [the 26 stated witnesses](Uniform2754WorkerThreeFourReceipt.md) at
`1ecf9bd5` as numerical inputs at these definitions.
The price is for the plans built by [scheduled](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofInvoice.lean#L28-L33) with
[the joint table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmLibrary.lean#L20-L22) and the same W. Its arguments are
width, load, d, lanes, final lane, expanded library and
the keep policy, at cut 26. The numerical comparison
uses none of `Funded`, `Current` or the two idle rules.
There is no need to identify the two **posted** rates
between revisions. The two parts of the sum in units
of 10⁻⁹ µG are

    6,334,534,243 + 952,579,650,540 = 958,914,184,783.

Apply [measuredBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftJoined.lean#L42-L50) to this E. For each load
q = i.val+1 use [joinedBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L117). Loads 1 and 2 vanish.
At 3–19, `joined i` is the sum of eight subtotals at the
published settings. In particular for 6–19 the Lean proof
already uses `flight6` through `flight19` with
[entire](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean#L146-L162). The outstanding price is for the sum.

At 20–28, `joinedBound` is reflexivity. Bound `measured i`
itself. The [last nine walk estimates](Uniform2754WorkerThreeLastWalk.md#1-from-measured-to-eight-subtotals) use the
flight comparison for that purpose. The conditional theorem
[joined_large_of_charges](https://github.com/bramcohen/shrincsplus-ring-golf/blob/927dd6c0deb8bed521dd1e40876579c7aa6bc0fa/src/Uniform2754LightLargeTickets.lean#L25-L50) gives the price
from the stated checks, prefixes, menu and ticket bounds.
The instances are still needed on that route. Writing out
their guard rows in [the measured text format](Uniform2754WorkerThreeLastWalk.md#5-how-much-data-would-the-six-tests-need)
alone would exceed 32 MiB. A direct estimate can bypass
those checks.

Keep [the grid and menu identifications](Uniform2754WorkerThreeWalk.md#1-what-the-calculation-evaluates) for the numerical
inputs. The terms of [the terminal sum](Uniform2754WorkerThreeLastWalk.md#3-adding-the-prices) are as follows,
again in 10⁻⁹ µG.

| Loads | Natural | With paid 3–5 |
|---|---:|---:|
| 3–5 | 16,806 | 1,382,519,568 |
| 6–28 | 103,713,886,858 | 103,713,886,858 |
| Total | 103,713,903,664 | 105,096,406,426 |

In the last column replace only the first three nonzero
bounds, by [paidJoinedThree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean#L59), [paidJoinedFourOnce](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean#L49) and
[paidJoinedFive](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean#L58) **including** their [reference terms](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRadiusProofJointShiftForecast.lean#L49-L54).
The sum for 6–28 is unchanged. The deck in (1) is the
one priced by both columns.

### 2.3 What must agree for a warm price to transfer

Only transfer the **numerical witness**. For load i.val+1
we need the same allowed local policies and the same value
of `localCharge U i K` for the policy K of that witness.
More generally it suffices to exhibit a policy here with no
larger charge. We do not need equality of proofs of
`Ready`, nor need we transport any `Funded` implication.

Here is a sufficient equality test, in evaluation order.

1. In [charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofInvoice.lean#L28-L42) and [planRate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimSweep.lean#L130-L136) match `Load.commonPrice`,
   `Load.unitCap`, the width, the load, the four digits d and
   [rootMix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OrdinaryHistoryProbePickBandsWell.lean#L136-L137). For each d the plan is [scheduled](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProofInvoice.lean#L28-L33) with the
   same cut 26, U and keep decisions. [initial](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimSweep.lean#L111-L112) returns
   zero at count zero. Otherwise it calls [read](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimSweep.lean#L31-L38) at depth
   seven on the state with that count and other fields zero.
2. Use [the Tight canonical plan](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProof.lean#L129-L150), with the same marked
   states, step, rates and sums. A rejected state reads
   `loose` using [the tail](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProof.lean#L45-L50) and [the rough cost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainWarmProof.lean#L88-L94) at its
   base. A kept state reads `fine`, which uses
   `pairedStep` and tests `keep` at the next state,
   ending at [pooled](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimOffsetAction.lean#L188-L191) with [the joint table](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmLibrary.lean#L20-L22). Equality for
   each read follows by induction from depth zero through
   seven. This also covers a policy that switches to
   `loose` before reaching the terminal pair.
3. For the two numerical lane functions match [lanes and finalLane](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimAction.lean#L316-L324),
   the [shelf](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimBooks.lean#L38-L44) catalogues and the final
   `HistU16B8N1.catalogue`. Match their [signed reads](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimBook.lean#L47-L51),
   [rounding and scales](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimBook.lean#L73-L79) and masks. These are actual
   histogram entries, including the short reads.
4. For W match [sharedRaw](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmMasks.lean#L48-L66) and [Raw.expand](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimFeature.lean#L156-L162), including
   the front and back groupings, [initialRows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimStack.lean#L94-L126), [finalRows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimStack.lean#L136-L151),
   program and menu data. The [ticket arithmetic](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimStack.lean#L28-L46) uses
   [firstMenu and anchor](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimStarts.lean#L42-L46), [earlyUnit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimOwners.lean#L20-L21) and, via
   [rateTicket](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimFeature.lean#L233-L234) and [endPair](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimDuplex.lean#L262-L263), [lateUnit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimShared.lean#L17-L18) and [fresh](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimFees.lean#L39-L43).
   Their ticket fees reduce to [Repeated.fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754OrdinaryHistoryDrawFee.lean#L15-L21). For both branches
   of the plan match the resulting polynomial reads,
   [terminal context](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimOffsetTerminal.lean#L66-L79), [menuCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmQuote.lean#L181-L184), [kernel](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmKernel.lean#L10-L15), [rough](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimRough.lean#L62-L70),
   [broadCost](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimBroad.lean#L26-L29) and [price](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimBridge.lean#L45-L49). The idle lists in the kernel
   use fixed [tiers](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimWarmLabels.lean#L113-L115) of [unspentFee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimVacant.lean#L22-L22).

Thus `initial` on these plans does **not** evaluate
`pairRate`. It reads the indicated numeric functions
and supplied data. The differing `none,none` branch is
used by [the physical point](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainRimRoles.lean#L60-L67) through the proof that a
quoted row dominates the actual histories. Its replacement
would change that comparison. Here §2.1 gives it afresh
for the installed rate.

The checks in §5 cover source bodies in this calculation.
The generated catalogue entries and guide must also agree.
For example the import tree of the row at this pin refers
to 38 `ChainRimHist` modules and `ChainRimGuide` outside
the checked source tree. We require equality of the
actual data, or a fresh numerical witness at the new data.
Matching the text of `scheduled` alone would not suffice.

## 3. Complete the other dates

Use T = 2²⁰ ticks per µG, all before the scale change.
Let I bound the interior and L bound the late dates in
ticks. These are totals over the same original loads as
in §1.

**Interior.** Choose [exactRows](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainPhysicalInvoiceSplit.lean#L9-L15) for X. Its validity is
reflexivity. By [splitTotal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainPhysicalInvoiceSplit.lean#L33-L38) its cost is exactly the sum
of the three actual prices for triples, other complete
cases and gaps. Use [the joint interior estimate](Uniform2754WorkerThreeInterior.md#1-the-amount-to-be-bounded) on
this sum. Its weight is T · 10⁶ · Load.commonPrice k i ·
Load.unitCap k. The last factor comes from occurrence
cost. At fixed k,i the first-date events are disjoint,
so the priced union over j = 1,…,27 pays the sum in
`cost exactRows i`. Use the 75 row ceilings of
[the interior calculation](Uniform2754WorkerThreeInterior.md#7-replay), including the spill once.
This gives

    T · totalCost exactRows ≤ I = 2,132,570,680.

This step needs no individual cutoff on any of the
three classes. In particular bringing the gap estimate
in again would count part of the same union twice.

**Late.** By [pooled_split](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpPooled.lean#L10-L29) it suffices to add the next
three tick ceilings. Here the load sum begins at three.

| Part | Ticks | Input |
|---|---:|---|
| Direct | 665,816,948 | [Twelve dates](Uniform2754WorkerThreeLate.md#1-reduction-and-units) |
| Projected | 89,133,172 | [Shared plans](Uniform2754WorkerThreeLateProjection.md#1-which-statements-suffice) |
| Incomplete | 384,789,314 | [weightedIncompleteClosed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpIncompleteClosed.lean#L16-L25) |

For the direct term use [direct_le_charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpDirectBound.lean#L21-L28) on the twelve
cells of loads 3–6. Above those loads apply [satDirect](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofSatDirect.lean#L19-L31)
to each of the 66 calculated opening numerators and use
one ceiling after all dates of a width and load. This
gives respectively 16,334,585 and 649,482,363 ticks.
Use [pooled_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpPooled.lean#L37-L44) to sum them. For the projected term keep
the 447 prices in [sharedProjection](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpSharedTotal.lean#L23-L45) at their own dates
and widths. Blank entries cost zero. The first loads
at dates 32–34, 35, 36–39 are respectively 10, 9 and 11,
giving 3·(3·19+20+4·18) entries. Use [the plan comparison](Uniform2754WorkerThreeLateProjection.md#3-building-a-plan)
on that domain. For the final term use the one pooled
bound, without dividing it between dates. Thus

    T · 10⁶ · Edge.late ≤ L = 1,139,739,434.

**Physical conclusion.** Apply [lowBill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainPhysicalInvoiceBudget.lean#L10-L18) at X as above,
with retained allowance w+t+0.123 from (1), budget I/T
and late allowance L/T. The needed balance is equality
for the following choice of ℓ.

    10⁶ · smallBill deepRate ≤ ℓ = w + t + (I+L)/T + 9.322.          (2)

The constant is 0.123 + 9.199. The first part belongs to
the four layers and the second to date zero. In a proof
directly via [the outside invoice](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainPhysicalInvoice.lean#L49-L53), 223761/100 cancels
by [outsideSigned](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754FinalBalance21.lean#L22-L33). It supplies no additional charge or
credit. Equation (2) requires no price on large loads.

## 4. Scale the two terms separately

Write s = 5713/4002 = 197/138 and f = 5713/4379 = 197/151.
By [primaryLowClosed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754PairedLowComplete.lean#L50-L53) the paired price in µG already
includes the ratio 4379/4002. Hence [paired_candidate](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2752M1.lean#L62-L81)
at scale s gives the paired term below, and (2) gives
the deep term. Use the first equality of §1.

    M₁ = 10⁶ s · tableCost repairRate
       ≤ f · 2786.815191 + s · ℓ.                                   (3)

This is the quantity in both columns, with the original
`repairRate`. It is independent of every ordinary root,
including any choice of diagonal. With the exact tick
totals and the two terminal inputs the upper bounds are
as follows, rounded **up** to nine places.

| Terminal | Four layers with surcharge | ℓ | M₁ |
|---|---:|---:|---:|
| Natural | 1,062.751088447 | 4,192.668199486 | 9,620.964522153 |
| Paid at 3–5 | 1,064.133591209 | 4,194.050702248 | 9,622.938094936 |

### 4.1 An integer test for replacement bounds

Let W₉ and T₉ be upper bounds for w and t in **billionths**
of a µG. Use any integer I and L from §3, including
coarser upper bounds. Put

    Z = 2048 (W₉+T₉) + 1953125 (I+L).

The common denominator B = 2048·10⁹ = 1953125·2²⁰
gives ℓ = 9.322 + Z/B for these ceilings. The right
side of (3) is at most m exactly when

    Z ≤ floor(B ((m − f · 2786.815191)/s − 9.322)).

| m | Integer on the right | Maximum W₉+T₉ at the §3 figures |
|---|---:|---:|
| 9,712 | 8,698,096,117,516,211 | 1,126,399,133,842 |
| 10,375 | 9,649,262,168,277,633 | 1,590,835,682,066 |

For instance the paid row gives Z = 8,570,324,382,202,282.
Even taking the two older allowances 723,609,753 and
89,609,654 for direct and projected in [the late target](https://github.com/bramcohen/shrincsplus-ring-golf/blob/c0f310491e0ac341dd9add0edce702d5c996e66b/src/Uniform2754ChainLateProofDpWeightedClose.lean#L7-L14)
with the same incomplete term, that row still fits 9,712.
Use the first line for ordinary calculations requiring
that tighter allowance.

For the second line it suffices to have I/T ≤ 2034,
L/T ≤ 1087 and **w+t ≤ 1590**. Then ℓ ≤ 4720.322 and
M₁ ≤ 10374.209440279. One sufficient split is w ≤ 960,
t ≤ 630. Using the three paid rows, this leaves

    ∑_{5 ≤ i.val ≤ 27} joined i ≤ 628.617480432

as a sufficient terminal check. Loads 3–5
cost 1.382519568 as in §2.2. The two date estimates
satisfy these rounded hypotheses even if the 809 extra
display ticks of [the interior check](Uniform2754WorkerThreeInterior.md#7-replay) are included.

## 5. Reproduction and limits

From `docs/reduction`, with the referenced Git objects,
run the following source and arithmetic check.

```sh
python3 -IB scripts/Uniform2754WorkerThreeRepair.py
```

[The script](scripts/Uniform2754WorkerThreeRepair.py) checks
the split, reads the price declarations and tables, and
computes the integer tests with rational arithmetic. It
compares the local import sets of the named row and date
inputs against `d2d52014` and `1a72f82b`, respectively.
It also checks the pricing files in §2.3 against `1ecf9bd5`,
checks the body of `earlyUnit` in the changed owners file,
counts the absent catalogue imports
and compares the existing joint-radius files against
`fdc99f47`. Three of the latter files have changed only
their import lines. These are checks on the specified
sources. Imports outside the local tree, including
generated dependencies, are outside this comparison.

For a replay from the numerical logs use the commands
below. The walk and late replays use the toolchains in
[the walk instructions](Uniform2754WorkerThreeLastWalk.md#4-reproduction) and [the late instructions](Uniform2754WorkerThreeLate.md#6-reproduction-and-ledger).
The interior calculation is long and can be split by
load as described in [the interior calculation](Uniform2754WorkerThreeInterior.md#7-replay). Give
all the disjoint traces as the last arguments.

```sh
out=$(mktemp -d)
p=scripts/Uniform2754WorkerThree
python3 -IB "${p}Walk.py" $(seq 3 12) > "$out/walk"
python3 -IB "${p}HighWalk.py" $(seq 13 28) > "$out/high"
python3 -IB "${p}Late.py" --trace > "$out/direct"
python3 -IB "${p}LateProjection.py" --trace > "$out/projected"
python3 -IB "${p}Interior.py" --trace > "$out/interior"
python3 -IB "${p}Repair.py" --logs "$out/walk" "$out/high" \
    "$out/direct" "$out/projected" "$out/interior"
```

This checks all 624 terminal stage prices against their
width sums, the 66 direct numerators against their price
conversions, coverage of the projected groups and their
date totals, and the 75 interior rows with 1,200 displayed
bracket ceilings. To preserve those details across split
runs the script hashes the sorted lines starting with
`Load `, `Plan ` or `Part ` separately. For the stage
lines prefix each `stages ` line by the load and one
space before sorting. Each line ends with a single LF.
The check relies on the computations producing the logs
for the underlying inequalities. Neither replay checks
Lean proofs.
