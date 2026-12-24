# From a gap event to the Incomplete invoice

[Lean statement](../src/Uniform2754IncompleteRowsSound.lean) · [Ownership argument](archive/Uniform2754ChainRimPostLagGapOwnership.md) · [Stored inputs](IncompleteRowInputs.md)

**Target.** This note concerns checklist item 2.1.5, the `incomplete` price line, which the 2,753 line and the 2,752 candidate both keep ([CHECKLIST.md](CHECKLIST.md), item 2.1.5). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

## Contract and units

`Physical.IncompleteRowsSound D` asks for an inequality for **each** served cell. With
`t = j.val + 1`, `q = i.val + 1`, width index `k`, and `A = D j k i`, it reads

```
occurrenceCost (gapAt j.val) k q
  ≤ Load.unitCap k * 2 * ∑ L = 1 … gapLimit q (t+11), A.atLength q L.
```

The Lean quantifiers use `Triple.inRange` and the load test of `Lag.served`.
This is t = 2…28, q = 4…28, three widths, hence 2,025 cells.
`Ordinary2754.interior` and the replay include three more dates (`Ordinary2754.interior j` is `1 ≤ j ∧ j ≤ 30`, so t = 2…31, `src/Uniform2754OrdinarySplit.lean:11-12`; its only literals are these two date bounds, and "2754" appears only in its namespace name, `Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754`). [IncompleteRowInputs.md](IncompleteRowInputs.md) counts the replay's rows instead: its 84 (width, q) pairs match 3 widths × 28 loads, the full index `Fin 3 → Fin 28` of `GapData` (line 186 of the Lean file), and its t = 2…31 are the dates of `Ordinary2754.interior`, so the 2,025 cells here are the 2,520 rows with q ≥ 4 and t ≤ 28, and the other 495 (q = 1…3 at any date, 270; or q ≥ 4 at t = 29…31, 225) are outside `IncompleteRowsSound` (the match of 84 with 3 × 28 is by count, since the script is not public).
`occurrenceCost` already multiplies the ticket average by `Load.unitCap`.
Here moments are in probability units. Strip any archived width/load weighting
before substituting them. `Lag.cost` applies `Load.commonPrice` and 10⁶ once.
`incomplete_budget` uses `arrange` and `tableMono` to hand the result to
`physicalLow` given a separate numerical bound on `totalCost (incompleteQuote D)`.
The target is 482 μG. Neither quoted paper total is a Lean certificate. (482 is the quote for the 2,753 line; the batched target on `main` is 508.13: docs/SKELETON.md:685)

The family D stores **one selected alternative** at each minimum in the replay.
Prove soundness for each admissible choice with complete input data, then use
the choices that give the budget. In particular, the route may vary by marker
key and secondary size, but stays fixed across the marking degrees in a dot
product. Taking a minimum for each marking degree would require a new argument.
An arbitrary D can omit witnesses or set the moments to zero. The proposition
is the goal for the intended D, never an assertion about every D.

* `Row.moment` bounds the true, stopped D1 moments M[0…q]. For explicit forests,
  `Primary.mass` is the scalar edge fee times max M[k+d]/p^d with zero degree
  vector, or the alias fee times this maximum plus the degree coefficients
  against M[k+d]. Here k counts secondary labels. The list must include all
  admissible keys at that size. Extend marker vectors by zeros above k.
* Tilt uses the chosen price p, max M[d]/p^d, the area factor and one vector.
  `marks` includes coefficient extraction and the marker-side interpolation.
  The zeroth entry uses the constant coefficient. The singleton is suppressed
  by the suffix rate. The positive slope, degree, edge, alias, marker, tilt,
  area, rho and moment inputs still require bounds. A positive price alone
  does not validate any of those inputs.
* `rate` takes the fixed path or a cut. The phase is a dyadic. The path is a
  numerator and denominator. For cut b, use a = max(0,t+22−b) in position prices
  and divide by 2^((b−t−22)₊(r−1)₊) outside the chord. `names` charges
  r! (q−r) falling (h−r) / 2048^h, zero outside r ≤ h ≤ q.
  `waveWeight` sums all splits of r across offsets zero and four.
  `terminal` reads the end fold at zero incoming centers or uses the guard
  directly. `fee` includes m!, with d! added only at cut 44.
  `Roots.sound` requires a rational upper root by a power check.
  A concrete evaluator must also bound all rounding and the two independent
  interpolations. It cannot infer monotonicity of an arbitrary upper-root
  implementation from that check alone.

## Proof order and coverage

Each item names the closest available Lean results and the remaining step.
Use finite sums of nonnegative, labelled assignments throughout. Select
witnesses on the actual event before relaxing any avoidance condition.

1. **Ticket law and stop.** `Alias29ContactsPartition.occurrenceCost` (in
   `Reentry`), `deepAt`, `Contacts.First`, `Event.regular` and `gapAt` fix
   the event. `HighSourceJointFactor` has `separatePins` and
   `HighSourceJointFuture` has `continuation` for specified releases.
   Construct the D1 direct/immediate history sum stopped at t, retaining the
   current failure in its actual word. Prove the product-law comparison for
   that sum, including the bit reaching t, unexposed later target directions
   and independence of later words. No independence of digits within a word.
2. **Ordered moments.** `HighSourcePhysical.physicalRelease` gives a geometric
   release condition. Its `physicalFee` requires a complete trail. Extend to
   split trails, prove the initial multiplier and the single compulsory +1
   exception at generation nine, and justify discarding optional contacts.
   For injections into exactly q names, `ordered_extension` and
   `stopped_extension` in [IncompleteExtension](../src/Uniform2754IncompleteExtension.lean)
   prove M[d+1] ≥ (q−d)M[d]/2048 under nonnegative weights and the pointwise
   rate floor 1/2048. Establish these hypotheses on the true history sum
   before substituting ceilings. Delete impossible degrees before padding.
3. **Primary geometry.** `vacancy`, `chooseGap`, `bothSides`, `selectGap`,
   `gapShape`, `Split.roles` and `Split.length` give the leftmost widest gap,
   the asymmetric trails and at most q+2 roles. `Many.fromGap`, `rootLimit`
   and `gapControl` give the new frame and horizon. Prove reflected support
   exclusion, the unrolled first-position rates, and the map from each trail
   to the side recurrence with endpoints and any symmetric re-pruning.
4. **Repeated primary names.** `roleUnique` controls roles, not injectivity of
   their underlying labels. Prove the generation-ten opposite-edge case,
   source uniqueness, flag orientation, destination fee times source premium
   and chronological last pin. Derive the edge bound and the disjoint
   degree-plus-alias alternative, charging each name once at its first stop.
5. **Secondary selection.** `Many.one`, `clippedKeys`, `advance`, `forest` and
   `gapControl` supply an injective `Many.Packed` at legal heights. Instantiate
   J = min(35−t,10−ceil(log₂ L)), R = t+11+J. For the short branch prove
   2G < L·2^J, grid rescaling, the last-generation difference and the
   weighted marked-list recurrence. Distinctness inside this list leaves
   cross-list reuse to account for.
6. **Secondary prices.** `HighSourceCensusRate.rateAfter_small` and
   `rateAfter_floor` bound free-bit rates. For fresh names apply the moment
   extension. For old names count preimages in the expanded interval of
   the last stop, prove the ordered upper sum over possible positions and
   relax collisions by positivity. Derive M[d+k], the scalar premium and the
   deletion of degrees above q.
7. **Area alternative.** `IncompletePhaseLoss.tighter` is arithmetic. Prove
   the residual bound V (zero at R=46), area necessity, exponential indicator
   and occupied-site expansion. Remove each reused fresh factor exactly once,
   allow the bonus only at the last real stop, and justify extra positive
   factors, extraction at positive x and the separate constant term.
8. **Target probes.** Freeze helper paths pointwise. `spanFirst` and
   `vacanciesFirst` in `Uniform2754HighSourceOrbitFirstWindow` require a
   valid capacity and a book. The high-load corollaries start at 29. Supply
   the low-load witnesses, prove `SweepIsCount`, count full wraps and the
   residual run, justify the holes bound and compose over subsequences.
   `IncompletePhaseLossData` and `IncompletePhaseData` check arithmetic only.
9. **Path or cut.** For `IncompletePath.path` prove the original Uniform12
   specs, one fresh send test per word and the two GuardT candidates with
   summed rank probability 6814/13005. For a cut, count fibres before
   averaging helpers, retain future words and bits, and establish the phase
   comparison below. `IncompletePathData` checks the numerical recurrence.
10. **First use and restoration.** Use `rateAfter_small` and `rateAfter_floor`
    after the last pin. For a pin later than the first suffix use, prove
    domination on the entire fixed bridge by restoring its fair bits with
    factor 2^(d−c). Keep all later uses on the same path. Derive Bᵢ and xᵢ.
    Prove affine invertibility modulo 2049, position-independent anchor
    choice and the θᵢ bound on a whole assignment. A marginal bound alone
    loses the later uses of that owner.
11. **Marking.** Expand around the maximal xᵢ/θᵢ, inject every nonconstant
    subset by adjoining the anchor, and prove the geometric-mean inequality.
    Derive the missing singleton, common negative-offset factor, `names`
    multiplicities and both Hölder chords. The tilt nodes differ from the
    suffix nodes. Use the positive assignment expansion before any signed
    table identities.
12. **Last two words.** `Geometry.noReturn`, `IncompleteWord.live_mass`,
    `fresh_mass`, `IncompleteEndFold.tableOf` and `lin_sum` supply local
    geometry and laws. Prove disjoint alternate contacts, actual
    visit/send/entry partition, exact rank masks, ordered fresh-name division
    and survivor handoff. For each failure prove the outer-half alternative,
    minimal-list bound rho, timing and separation from other halves. Relate
    these choices to `spot`, `repair` and `wordKernel`.
13. **Guard and end routes.** `guardSupport`, `noEarlyGuard`, `ageGuard`,
    `mergedJoint`, `mergedEq` and `IncompleteFeesLink.fees_eq` support the
    guard comparison. Select at most four actual contributors and exclude
    overlap with ordinary and outer witnesses, including the silent bit at
    45. Derive the survivor binomial and fresh factorials, then match
    `guardSeed`, `chain36`, `chain40`, `cut44` with the correct first charges.
    For earlier cuts `IncompleteSeedLink.seed_terminal` covers k+h ≤ 28.
    Prove the diagonal 29 link or prove it unnecessary by a reachable-state
    argument. No 29th physical helper is available.
14. **Extensions through 32 and 28.** `IncompleteWord.tensor` and
    `IncompleteLaw.block32` / `block28` encode the word policies. Establish
    the actual good/bad partition before dropping avoidance. For the outer
    width 512 prove endpoint grouping, residual quota, horizon and conflict
    deductions. For the inner quarter prove silence, midpoint and edge
    prices, exclusions and disjointness from the single outer witness.
    `IncompleteCapLink.cap_capacity` covers the specified 13 cap reads.
    `marks_data` and `mask_bnd` check polynomial arithmetic. Prove each
    full, fractional and unconditional choice valid with the later count
    fixed and earlier slot counts updated in order.
15. **Return transport.** `ageOrdinary` and `ageGuard` are starting points.
    Certify within-word exclusions, chronological order across words and
    grouped edge/interior preimage fees, distinguishing ordinary and guard
    lag nine. Count reused slots and permutations, remove each paid later
    demand once, and match `contract`, `returns` and `kernel`. Prove the
    unreachable discounted fourth class, early/late offset relaxation and
    truncation. This assignment-to-fold comparison is the missing
    `IncompleteProcessFold`.
16. **Assembly.** `IncompleteClosed29.reach32_closed`, `entry32_closed` and
    `entry28_closed` cover the wave fold for the blocks above.
    `IncompleteEndFold.rowBound` still requires a reach certificate.
    Sum the positive bounds by length, apply the single exceptional factor,
    then use `incomplete_budget`. End tables, input ceilings, directed
    arithmetic and the summed budget remain separate numerical work.

## Two checks on the cut argument

* **Lag resolved.** The first source filter permits b−t = 11…13, but
  t+22−b ≤ 8 excludes all three. `cut_lag` proves b−t ≥ 14.
* **Use the uncapped projection.** The archived `phaseOf` takes the minimum
  with one. A free 14-bit flight has 16,384 strings and some sites have
  eight preimages, so total probability ≤ 1 alone does not give the
  1/2049 point bound. The Lean route uses `projection` directly, with
  `Windows.checked` requiring first-overlap books for loads 4…28. Each
  probe of length ≤ 11 charges the window plus q, capped at the entire
  probe space. Longer probe steps grant one, adding no test. The final
  projection charges 2049 / 2^min(11,b−r) against each earlier reach.
  There is no final minimum with one.
* `PhaseCovers` states the remaining arithmetic comparison with the archived
  phase. The replay already pays the maximum ratio across cuts once.
  Of 2,500 served cut triples, 190 corrected projections exceed one.
  All 2,025 cell factors match the upward-rounded comparison. The
  first-overlap books, physical probe argument and numerical comparison
  must be supplied when instantiating the route.
