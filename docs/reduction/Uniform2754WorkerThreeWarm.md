# Which no-ticket rate pays for an actual history?

> **Walk update.** The later Walk totals quoted below used the earlier
> admission rule. The corrected terminal total with the three small paid
> bounds is 114.847216979 µG. It still fits the 117.578906 µG allowance.
> See [Refined Walk bills](Uniform2754WorkerThreeWalkBill2752.md).

**Paper proof, unrefereed.** The factor **4/2048** is a valid upper
bound on the affected histories. The installed factor 8/2048 also
bounds them. The equality `Current` and even the restricted conclusion
of `activated` fail with the latter factor. Install the revised rate
at the history step. The [958.920 µG budget](Uniform2754WorkerThreeDependencies.md#the-four-price-inputs)
requires an integrated rebuild and a terminal sum bound.

Use the [warm source tree](https://github.com/bramcohen/shrincsplus-ring-golf/tree/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src)
unless another revision is specified. Here `H/` means
`Uniform2754OrdinaryHistory`, `R/` means `Uniform2754ChainRim`
and `P/` means `H/ProbePick`.

## Physical proof

Only consider a label outside the first owners with both tickets absent.
The selected labels use their own offers. In [H/DrawPrecise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L16-L85),
`preciseOwner` supplies `onlyLate` with the history after word 8.
Restrict it to the required subset with `smaller`. Write the result as

    Paired.History p key w U 9 M v.

Take `Width u` and `(w.site 0).val < u` as in that theorem. The two
outputs we need are

    Input p w U (Flex.normalize v) (Warm.basicWeight v M)
    Qualified p w U (Flex.normalize v) (Warm.basicWeight v M).

The second output includes a bound at individual sites. By
`Warm.normalScale`, the rows in both outputs have weights
`M * Warm.basicWeight v 1 flag`. For a live label or a false flag
the weight is M. Otherwise it is M times `Warm.units v / 2048`.

### A fixed site

Write s = 4a+i+1 for the release date of `released a i r m`.
The only change is for s > 25, a ≤ 7 and ¬(r = 4 ∧ m = true).
Thus 26 ≤ s ≤ 32. Write P = 1 for a marked release and P = r
otherwise. The [history](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairStatus.lean#L48-L56) gives a common site at s,
a nonzero displacement from w of magnitude at most r, and the
following count. For each fixed string of directions from s through
43 there are at most M/(P·2^(44−s)) elements of U.

Let t ∈ [36,44] and h = t−s. For a fixed site at t, the h directions
after release form an integer in [0,2^h) in one residue class modulo
2049. This follows by iterating the update x ↦ 2x + bit. Fix also
the directions from t through 43. Summing the history count over the
possible leading strings gives, after multiplication by 2^(44−t),

    M · ceil(2^h / 2049) / (P · 2^h).                            (1)

This proves the sparse bound, so it remains valid on every subset.
It also bounds the ordinary site count after summing the suffixes.
For h ≥ 9, the ceiling is at most 2^(h−9) since 2049 ≥ 512.
For h = 8 the ceiling is 1. Hence (1) is at most M·4/2048 if h ≥ 9,
or if h = 8 and P ≥ 2. In the changed cases r = 4 forces P = 4.
It suffices to show age at least eight, and at least nine for r ≤ 2.

### Where a site can be charged

A displacement of magnitude at most r at release becomes a displacement
with an integer representative z satisfying |z| < (r+1)·2^h.
Indeed each path adds a number in [0,2^h) to its scaled start.
Thus |z| ≤ 639 at age at most seven for r ≤ 4, and |z| ≤ 767
at age at most eight for r ≤ 2.

* **Runs.** For a nonempty run of toll one, its first arrival fixes
  the site at t = 36 + `first8` and is a [demand](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsDemand.lean#L7-L16).
  A demand is far, excluding every representative of magnitude ≤ 1022.
  Both age conditions follow. The run fixes the next
  `finalBit8 − first8` directions, giving the factor `bits8` by
  the same suffix count. This is the [longArrive](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinLongBill.lean#L19-L27) bound.
  Toll zero uses the old mass. Empty pools cost zero.
* **Guard and stamps.** At 44 the age is at least twelve. A later
  stamp at fixed column determines the site at 44 since doubling
  modulo 2049 is injective. For a stamp before 44 at t = i₀+1+j,
  the sibling marker gives 1024 < (r+1)·2^h
  ([markerAge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinDistance.lean#L42-L51)). To see the separation directly, i₀ ≥ 36
  gives j ≤ 6. The sibling differs by one at i₀+1. Relative to its
  scaled site the marker offset is 1024+x or 2^j−1−(1024+x), with
  0 ≤ x ≤ 2^j/2. Subtract the j-step offset of w in [0,2^j).
  Modulo 2049 the result differs from ±1024 by at most
  2^j + 2^j + 2^j/2 ≤ 160, including the scaled sibling displacement.
  This too excludes both short ages. Apply (1) per column and sum
  the 1020 columns once.
* **Signed rows.** For the [point clause of Law](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbeSeamLaw.lean#L16-L21), take
  t = 36+n, 0 ≤ n ≤ 8. At n = 8 use the guard argument.
  Otherwise a frontier site is an alias of a site reached in n steps
  from w at 36. Subtracting the two n-step offsets adds at most
  2^n−1 to |z|. If h ≤ 7 then n ≤ h and the new magnitude is at most
  639+127 = 766. For r ≤ 2 and h ≤ 8 it is at most 767+255 = 1022.
  Both contradict [alias separation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsReturn.lean#L29-L32), which requires at
  least 1024. This even works for s ≤ 36. For s ≤ 32 the latter
  estimate improves to 767+15 = 782. Formula (1) applies to the whole
  pinned subset with its remaining suffixes fixed.

The start condition is the first field of the history and its total
mass is at most M. These checks give all six [Input fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinFlexBill.lean#L10-L18)
and the extra mass and point fields of `Law` for the changed releases.
For all other statuses the old bounds apply unchanged. A centered
label uses its existing sparse history at 36 in `Qualified`.
The midpoint already proves the `Input` part in [Warm.basic](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L157-L204). For the `Law` extension see the [signed proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a9c97f77c9a6073133dadd0bbdd950cbde5ef6aa/src/Uniform2754ChainRimWarm.lean#L12-L58).

## Why a change at the last inequality fails

In [R/WarmIdle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmIdle.lean#L23-L47), `activated` reduces the idle owner's
`unitFee` to f = `pairRate v u none none`. To pass the quote from
`quotedAt` to this f by comparison one would need

    ∀ v u flag, 0 ≤ pairRate v u none none flag ∧
      pairRate v u none none flag ≤ Warm.basicWeight v 1 flag.

The inequality from `Warm.discount` goes the other way. Even limiting
the comparison to owners in [IdleBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmBoard.lean#L41-L50) fails. Take H = Unit,
u = 16, g constant `released 6 1 1 false`, r constant `plain dark`
and b constant `dark`. Check the hypotheses directly.

* [Well 7 g](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickBandsWell.lean#L18-L21) has three fields.
  For [domain](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryArrivalState.lean#L13-L17), 6 < 7, 1 < 4 and
  [Available 1 1 false](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairTariff.lean#L9-L10) holds by the first
  disjunct and 1 ≠ 4. Neither the [uniqueness](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryMarks.lean#L12-L16)
  nor the [regularSend](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickAdjRelease.lean#L17-L18)
  implication can fire because both require a true mark. Width does not enter.
* Only `centered` is [live](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairStatus.lean#L13-L15). At u = 16 as
  at any width the nonlive [menu](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairAdvance.lean#L8-L10) begins with
  `dark`. The [shape](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairChoice.lean#L23-L25) of `plain dark` is dark,
  so the first branch of [Status.after](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairStatus.lean#L33-L35) returns
  the old status regardless of the mark. Apply this at block seven
  in [afterwards](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsPairStep.lean#L13-L14) and again at block eight in
  [plainAfter](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinWideQuoted.lean#L16-L17). The final status
  is still released. Thus [active](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickNetTable.lean#L37-L38)
  is false on the entire carrier, proving [Clear](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimLabels.lean#L21-L22).

Take D empty, d = 0, root always none,
score zero, A and Z the vacant chart, B empty and the three empty
embeddings. The two empty functions witness nonempty picks. Both
images in `rest` are empty and the sole label is nonlive.

Here s = 26, so `endUnits` is 8. By `R/Owners.unclaimed`, f true
is 8/2048. The label is dark and high, so [R/WarmLabels.fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmLabels.lean#L18-L22)
is 4. The last conjunct of [P/AdjPad.quoted](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickAdjPad.lean#L30-L32) demands
8/2048 ≤ 4/2048. The physical estimate above cannot shrink a charge
already defined to be 8/2048.

## The exact obstruction to IdleBound

For the original `pairRate`, arbitrary u, g, r and b, one has

```text
IdleBound u g r b ↔
  (Clear g r b → ∀ j : darkLabels g r b, b j.val = .dark →
    endUnits (status g r b j.val) ≠ 8).
```

Indeed, every instance of the left side takes a proof of `Clear`.
Fix one. Put y = `Assignment.pack B x`. For j in [rest](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimLayout.lean#L15), exclusion
from the first image gives both exclusions of [offBoth](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimUnit.lean#L33-L40). Exclusion
from the second image puts j outside the image of `back r b y`.
These are the [first steps of activated](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmIdle.lean#L29-L39) and work for any r. Now
[unclaimed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimOwners.lean#L53-L59) with the nonempty picks gives
`f = Flex.basicWeight v 1` for v = [the final status](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimOwners.lean#L17-L18) of j.
It is nonlive by [the subtype condition](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickNetTable.lean#L37-L41). Thus
[the two values](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinFlexOrdinary.lean#L13-L14) are 1 and [e/2048](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndSimple.lean#L13), with
e = [endUnits v](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinEndRate.lean#L11-L14) in {1,8}.

Here [dormant](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmLabels.lean#L126-L127) is [(1, fee/2048)](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimVacant.lean#L22). The first five conjuncts
of `quoted` hold because e is nonnegative and 256e ≤ 2048. The sixth
says e ≤ fee. If b is dark at j, the fee is 1 for e = 1 and 4 for
e = 8 by the [high test](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimDormant.lean#L64-L65). Otherwise it is 8. This proves sufficiency.

For necessity, test each j using D empty and A = Z = [vacant](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickStages.lean#L24).
Use d = 0, root constantly none, score constantly zero and B empty.
All three [embeddings](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbeOwnerLayout.lean#L18) in [Side](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbeOwnerSplitLate.lean#L14-L17) then have empty
sources, including the one indexed by the complement of B. The two
empty functions belong to [picks](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickProject.lean#L19), and `rest` is the full subtype.
The sixth conjunct at j therefore forces the displayed condition.

In particular the constant example above works on every nonempty
finite H. No uniqueness condition restricts the number of copies of
an unmarked release. The repaired function `warmPairRate v u a b`
uses `Warm.basicWeight v 1` if a and b are both none, and
`pairRate v u a b` whenever either ticket is present. One must
apply this change where the history is priced, before using the quote.

## Installation and rebuild

Use the single change at [a9c97f77c9](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a9c97f77c9a6073133dadd0bbdd950cbde5ef6aa/src/Uniform2754ChainRimWarmSelected.lean#L1-L4) on the tree with
the desired warm theorem. All twelve Lean files in the overlay, including the two
unchanged helpers, match the generator output described in the
[installation note](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a74019b725b22b7a434983a2374c9ad0f94f975a/docs/archive/Uniform2754ChainRimWarm.md#L62-L71)
byte for byte. It adds two roots to the Lake file. The changes are
as follows.

| Source | Proof step |
|---|---|
| [H/DrawPrecise](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a9c97f77c9a6073133dadd0bbdd950cbde5ef6aa/src/Uniform2754OrdinaryHistoryDrawPrecise.lean#L1-L37) | Import `R/WarmBridge`. Change only `pairRate v u none none` to `Warm.basicWeight v 1`. In `onlyLate`, use `Warm.normalScale` and `Warm.basic hu hw (smaller next sub)`. |
| R/Warm and H/ProbeSignedLast | Add `Warm.narrow`, `Warm.freshAge` and `Warm.basicLaw`. Change the weight in `qualified`, use the new law for pending and released, and use `Warm.normalScale` in `lastLaw`. |
| H/AgeRate | In `pairAge`, use `Warm.discount v y` for two absent tickets to retain the age upper bound. |
| H/BucketRate | In `pairBucket`, use `Warm.discount v y` for two absent tickets to retain the bucket upper bound. |
| H/TimedRate | In `pairTimed`, use `Warm.discount v y` for two absent tickets to retain the timed upper bound. |
| H/Cluster | In `pairCluster`, use `Warm.discount v y` for two absent tickets to retain the cluster upper bound. |
| R/Owners | Return `Warm.basicWeight` in `unclaimed` by evaluating the two singleton visits. |
| R/Vacant | In `vacant` use `Warm.assignedNN` and compose `Warm.discount` with the old cap. |
| R/WarmSelected | Supply `Temperature.selected : Current` by reflexivity. |

The exact bills `actualFour`, `actualThree`, `totalResidual` and
`largeBill (during deepRate)` count the same physical events.
The direct replay price is independent of this rate. Only the
no-ticket true flag can fall. The old comparison targets, `endUnits`,
`Flex.basicWeight` and the warm 1, 4, 8 tiers stay fixed. Thus this
repair adds **zero** to the proposed warm allowance. A separate local
rate would need a new signed row and a consistent price through
`P/UnitFee`, `numericFee`, `best`, `netComputed`, `Tariffs` and `Due`.
Changing `IdleBound` alone leaves the original aggregate in place.

The edit sits in `H/DrawPrecise` itself. On `fdc99f47` the transitive
reverse import set in top-level Lean sources has **7,068** modules
including that file. Rebuild the dependency graph from source,
including the added `R/Warm` and `R/WarmSelected` (7,070 in this set
after the change). The alternative [03c2623bd6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/03c2623bd65fe1bb47ebe630e1d9adf24e0f951f/src/Uniform2754ChainRimWarmIdle.lean#L23-L29) puts the
signed lemmas in `H/ProbeSignedLast` and `Temperature.current` in
`R/WarmIdle`. Both single-commit diffs passed separate application
checks against `a74019b7` and `fdc99f47`. Choose one. Neither older
tip includes [WarmTail.close](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofWarmTail.lean#L85-L89). This review covered source
and arithmetic only. Include the generated dependencies when rebuilding.
The static count covers only the posted top-level sources.

## What closes the retained line

On the revised midpoint tree, import `R/WarmSelected` and take
`now = Temperature.selected`. The [prefix](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofAfterNine.lean#L10-L14) is
`Bulk.afterNine : Funded 9 (936815578798/10^9)`.
[CompleteWarm](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofCompleteWarm.lean#L50-L101) assembles the nineteen `Tight.Witness`
proofs for indices 9 through 27 as `allRemaining`. It proves
`WarmTail.warmRetained now due` by applying
`close afterNine now due allRemaining`. The conclusion is

    (∑ i : Fin 26, retainedAt i) ≤ 958920/1000 + dutyPrice E + 123/1000.

The midpoint [batchedTargets](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainPhysicalInvoiceBatched.lean#L11-L15) uses 958.920. Main at
`a74019b7` uses 951.624. Keep the midpoint target or use the explicit
bound in `close`. Also rebuild the prefix, since `Funded` quantifies
over `Current` and the old interpretation was vacuous.

### From the witnesses to the posted table at cut 26

Use [posted_le_retained](https://github.com/bramcohen/shrincsplus-ring-golf/blob/db2d411a6c224ce7f5197c16b9058d7e5f6ba486/src/Uniform2754ChainBandsPostedRetained.lean#L18-L28)
on main with the natural deck E of the next section. Take
Y = `fun _ q d => Temperature.joint sharedRaw.expand q d`.
This is the offset table in [sharedInvoice](../../src/Uniform2754ChainRimWarmShared.lean) 34–44
used by [afterThree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofQ3.lean) 55–58. The first premise is
`Direct guide (fun _ => Y)`, by
[jointValid](../../src/Uniform2754ChainRimWarmLibrary.lean) 52–54 at `now` and
[sharedReady](../../src/Uniform2754ChainRimWarmMasks.lean) 64–68. The second,
`Due guide E`, follows from `naturalChecked` below. The lemma
already splits the bands at three and bounds the posted cost by
the sum of `Adjusted.amount (fun _ => Y) E j` divided by 10^6.

For every offset table Y and positive unit, one has

    ∑ j, Adjusted.amount (fun _ => Y) E j
        ≤ Adjusted.directPrice unit Y + dutyPrice E.

Indeed unfold `Adjusted.retainedPrice` in
[combinedPrice](../../src/Uniform2754ChainRimWarmSweep.lean) 136–146 and cancel 123/1000 on both
sides. This is the general form of
[amount_sum_le](https://github.com/bramcohen/shrincsplus-ring-golf/blob/db2d411a6c224ce7f5197c16b9058d7e5f6ba486/src/Uniform2754ChainBandsPostedGuide.lean#L29-L36),
whose statement on main specializes to the candidate table. The
general step here is on paper. Use unit 2^500 to obtain

    10^6 · tableCost (posted (netComputed guide) 26)
        ≤ Adjusted.directPrice (2^500) Y + dutyPrice E.

To bound the first term, use the individual witnesses underlying
the retained estimate. [Tight.glue](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofRows.lean) 31–33 gives a
single policy. Apply [covers and total](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofInvoice.lean) 34–47
and [Adjusted.planLimit](../../src/Uniform2754ChainRimWarmSweep.lean) 152–154. Loads 1 and 2
have zero charge. The [third](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofQ3.lean) 34,
[fourth](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofFourPrice.lean) 225 and [next five](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofWarmTail.lean) 29–34
sum to 6.334534243 µG. The remaining nineteen from
`allRemaining` sum to 952.579650540 µG by
[budget](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainWarmProofWarmTail.lean) 75–83. Hence the direct price is at
most **958.914184783 µG**. With the terminal target below, the
posted allowance is 1076.493090783 µG. This argument requires
the repaired `Current` and compatible load witnesses. It uses
the offset receipts throughout and needs no comparison of
`directWord` with Y or of the natural deck with the pruned
or charged decks. The retained line above still includes 0.123.

### Terminal charge for the same guide

Take E = `naturalDeck gridUnit`, where [gridUnit](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointOwnerGrid22.lean#L30) is positive.
Then [naturalChecked](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftDeck.lean#L42-L53) supplies `due : Due guide E`
without a price hypothesis. [measuredBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftJoined.lean#L32-L51) and
[joinedBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L117) give

    dutyPrice E ≤ (∑ t : Fin 28, measured t) ≤ (∑ t : Fin 28, joined t).

It suffices to bound the last sum by 117.578906 µG. The first two
entries vanish by `joined`, `measured` and `forwardRate`.
Work in billionths of a µG. The [fiveReference sum](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftForecast.lean#L50-L54) is
113,464,707,401. The allowed excess is 4,114,198,599. The following
source bounds apply on the same deck.

| Load | Reference | Allowed excess used | Proof |
|---:|---:|---:|---|
| 3 | 5 | 350,957,695 | [paidJoinedThree](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightPriceThree.lean#L59-L79) |
| 4 | 763 | 54,625,308 | [paidJoinedFourOnce](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightFourOnce.lean#L49-L57) |
| 5 | 19,844 | 976,915,953 | [paidJoinedFive](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightFiveTotal.lean#L58-L66) |

Loads 6 to 28 mean 5 ≤ t.val ≤ 27. Subtracting the first
five references leaves 113,464,707,401 − (5 + 763 + 19,844)
= 113,464,686,789. Using the three source theorems above,
the sufficient check is therefore

    ∑ (joined t − fiveReference t) ≤ 2.731699643 µG,    5 ≤ t.val ≤ 27,

or equivalently ∑ joined t ≤ **116.196386432 µG** on that range.
Keep the differences signed. The last three lines of the proof of
[joinedPaid](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L125-L132) give the sum argument independently of its
warm policy. With this check, `WarmTail.batchedRetained now due`
applied to the terminal bound yields **1,076.621906 µG** including
the fee. Neither the rebuild nor this remaining sum follows from the
reference figures.

The later paper bounds in [Walk](Uniform2754WorkerThreeWalk.md),
[Spill](Uniform2754WorkerThreeSpill.md) and
[High regions](Uniform2754WorkerThreeHighWalk.md) use the
same target with alternative bounds from load three. They
give 30.101084708 µG through load 19 and leave 87.477821292 µG
for loads 20 to 28. [Last walk](Uniform2754WorkerThreeLastWalk.md)
now bounds that range by 73.612818956 µG. Thus the paper sum
on all loads is at most **103.713903664 µG**. Even using the three
coarser bounds here gives 105.096406426 µG. Use just one set of
bounds for loads 3 to 5. The direct posted price of at most
**1062.628088447 µG** with the Walk values still needs the
midpoint witnesses and `afterNine` with the repaired `Current`.

### Why use the natural deck?

The following compares the proof obligations for a formal check.
The paper calculation uses `naturalDeck gridUnit` to reuse the
warm prefix streams. The [ten-menu allocation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofTenBudget.lean#L14-L39)
asks for all 26 nonzero-load row bounds on `chargedDeck` and their sum.
The natural deck already has the three bounds above and a reduction
to eight stages per load. Its computation reuses the warm prefix
streams with terminal charges. Each row needs a proof of its ceiling.

* **Loads 6–19.** [joined](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightJoined.lean#L67-L117) already uses
  the settings and stage reduction for each of these loads. For each
  width i and stage p = 0,…,7, bound the sum over the four positions d
  in [subtotal](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightTotal.lean#L118-L157), including the width weight
  and conversion to µG. Stage 0 uses the marked prefix weights at 6
  and the five-contact terminal price. Stages 1–6 use the earlier
  weights, grouped by young state, and a shared continuation table.
  Stage 7 uses the binomial root sum. Keep the carried mass in
  [prescribed](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftMass.lean#L57-L66) and the indicated integer
  denominators. Round each combined width and stage price up once.
* **Load 6 has a shortcut.** [Six.TaggedOK.bill](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightSixTransfer.lean#L162-L216)
  accepts three verified counters and 24 upper bounds in billionths.
  Its `readyInvoice` needs the menu inequalities, a valid starting fee
  and six checked transitions per width. The `TaggedOK` hypothesis
  [requires q ≤ 6](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightSixTransfer.lean#L69-L76). For larger loads,
  use the general stage sum or prove a wider bound.
* **Loads 20–28.** Here `joined t = measured t`. Following
  [ReplayQ19](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftReplayQ19.lean#L10-L94), supply the settings,
  [Check](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftReplayTotal.lean#L43-L63) and [ready](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightTop.lean#L54-L59)
  for each new load. Apply `flightUpper` and `entire` to reach the same
  eight stages. With only `Check`, `loadUpper` allows a direct bound
  on `loadReplay`.

That plan has 23·3·8 = **552 width and stage sums**. Sum the ceilings
and compare with 116.196386432 µG. The number of sums excludes the
work of generating and checking their inputs. For the load-five proof,
`fdc99f47` omits [FiveFlat](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7a03564af29e6cb62d7cad2626e4cb7b18e06fc7/src/Uniform2754ChainRadiusProofJointShiftLightFiveFlat.lean#L1)
and [FiveMenus](https://github.com/bramcohen/shrincsplus-ring-golf/blob/7a03564af29e6cb62d7cad2626e4cb7b18e06fc7/src/Uniform2754ChainRadiusProofJointShiftLightFiveMenus.lean#L1-L2).
Both are available at the linked revision. The midpoint and main at
`fe95037e` also lack four direct imports of
[SixRecAll](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRadiusProofJointShiftLightSixRecAll.lean#L1-L6),
namely SixRec16B, SixRec16C, SixRec32C and SixRec64C.
These four are listed alongside SixMenus and SixPacked among the
[excluded modules](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/tables/EXCLUDED.csv).
Reconstruct missing dependencies before relying on an integrated check.

Run [the integer checks](scripts/Uniform2754WorkerThreeWarm.py) with
`python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWarm.py`.
They cover 207 allowed released statuses at index nine (34 changed),
1,633 admissible pin inequalities, all three frontier bounds and the
four fee cases, including the failed quote. To match the load witnesses and price constants to
source, add `--source-dir` followed by the path to `src` at `fdc99f47`.
The script does not check Lean proofs or evaluate the terminal sum.
