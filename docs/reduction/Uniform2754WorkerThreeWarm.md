# Which no-ticket rate pays for an actual history?

**Paper proof, unrefereed.** The factor **4/2048** is a valid upper
bound on the affected histories. The installed factor 8/2048 also
bounds them. The equality `Current` and even the restricted conclusion
of `activated` fail with the latter factor. Install the revised rate
at the history step. The [958.920 µG budget](Uniform2754WorkerThreeDependencies.md#the-four-price-inputs)
still needs its numerical witnesses.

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
  639+127. For r ≤ 2 and h ≤ 8 it is at most 767+255 = 1022.
  Both contradict [alias separation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29ContactsReturn.lean#L29-L32), which requires at
  least 1024. This even works for s ≤ 36. For s ≤ 32 the latter
  estimate improves to 767+15 = 782. Formula (1) applies to the whole
  pinned subset with its remaining suffixes fixed.

The start condition is the first field of the history and its total
mass is at most M. These checks give all six [Input fields](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Alias29PinFlexBill.lean#L10-L18)
and the extra mass and point fields of `Law` for the changed releases.
For all other statuses the old bounds apply unchanged. A centered
label uses its existing sparse history at 36 in `Qualified`.
See [Warm.basic](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmCore.lean#L157-L204) and the [signed proof](https://github.com/bramcohen/shrincsplus-ring-golf/blob/a9c97f77c9a6073133dadd0bbdd950cbde5ef6aa/src/Uniform2754ChainRimWarm.lean#L12-L58).

## Why a change at the last inequality fails

In [R/WarmIdle](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmIdle.lean#L23-L47), `activated` reduces the idle owner's
`unitFee` to f = `pairRate v u none none`. To pass the quote from
`quotedAt` to this f by comparison one would need

    ∀ v u flag, 0 ≤ pairRate v u none none flag ∧
      pairRate v u none none flag ≤ Warm.basicWeight v 1 flag.

The inequality from `Warm.discount` goes the other way. Even limiting
the comparison to owners in [IdleBound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmBoard.lean#L41-L50) fails. Take H = Unit,
u = 16, g constant `released 6 1 1 false` and both runs dark. The
release has a < 7, i < 4 and valid radius. There are no true marks,
so `Well 7 g` holds. Dark is in the nonlive menu and preserves g at
both steps. Thus `Clear` holds. Take D empty, d = 0, root always none,
score zero, A and Z the vacant chart, B empty and the three empty
embeddings. The two empty functions witness nonempty picks. Both
images in `rest` are empty and the sole label is nonlive.

Here s = 26, so `endUnits` is 8. By `R/Owners.unclaimed`, f true
is 8/2048. The label is dark and high, so [R/WarmLabels.fee](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754ChainRimWarmLabels.lean#L18-L22)
is 4. The last conjunct of [P/AdjPad.quoted](https://github.com/bramcohen/shrincsplus-ring-golf/blob/fdc99f47ca9718e98513ea275d9c1398b76ca52f/src/Uniform2754OrdinaryHistoryProbePickAdjPad.lean#L30-L32) demands
8/2048 ≤ 4/2048. The physical estimate above cannot shrink a charge
already defined to be 8/2048.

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
| H/AgeRate, BucketRate, TimedRate, Cluster | In the no-ticket case of `pairAge`, `pairBucket`, `pairTimed`, `pairCluster` use `Warm.discount v y` in place of reflexivity. |
| R/Owners and R/Vacant | Return `Warm.basicWeight` in `unclaimed`. In `vacant` use `Warm.assignedNN` and compose `Warm.discount` with the old cap. |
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
and arithmetic only. An integrated Lean build remains open.

Apply `close` in the revised tree with `Funded 9 (936815578798/10^9)`,
the proved `Current`, `Due guide E` and all nineteen `Tight.Witness`
proofs for indices 9 through 27. In particular `Funded` quantifies
over `Current`. A proof using its old, vacuous interpretation cannot
be carried over without checking. The terminal price must also fit.

Run [the integer checks](scripts/Uniform2754WorkerThreeWarm.py) with
`python3 -IB docs/reduction/scripts/Uniform2754WorkerThreeWarm.py`.
They cover 207 allowed released statuses at index nine (34 changed),
1,633 admissible pin inequalities, the two frontier bounds and the
failed quote. They do not enumerate histories or certify the budget.
