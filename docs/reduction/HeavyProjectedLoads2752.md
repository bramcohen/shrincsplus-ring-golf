# H3 via two output projections and a shorter action list

Keep the cutoffs and masks of [HeavyGroupMajorant](HeavyGroupMajorant2752.md). Change the instant of the group projection, project a dead bit and combine actions before upward rounding. These changes can be made independently in the proof. The prices below require the stated combination.

## Projection after an ordinary step

At t = r.start compute the entire step with the **original** reset and rates. In each output replace group g by U(g), with U as in HeavyGroupMajorant. Collect before the next discard. Equivalently collect, map, collect again. The projected states have the same count invariants.

For the second projection take only dates 37 and 41. In the output of t = r.block−8 clear bit zero of flags. These are the first unshared steps after the corresponding even date prefix. This projection also preserves counts. Its key lemma, in the notation of HeavyCenterSubset, is

```lean
theorem low_bit_irrel {n : ℕ} (r : Row) (A : Finset (Cell n))
    (hj : r.last = 37 ∨ r.last = 41) (t : ℕ) (ht : r.block ≤ t + 8)
    (s : State) :
    onSet r A t s = onSet r A t {s with flags := s.flags / 2 * 2}
```

Induct backward with the relation of equal fields except for flags whose quotients by two agree. At the terminal step, compatible reads bits 1, 2 and 3. Its test for an extra mid value is false since the date is 1 modulo 4. At an earlier step the exponent in flag is at least one. The rebate tests therefore agree. All other action choices agree and the OR with flag preserves the relation. Apply set_step and sum. The same argument allows clearing the bit repeatedly thereafter.

For either projection P, with X the output of advance, prove

    value (onSet r A (t+1)) X ≤
      value (onSet r A (t+1)) (collect (X.map fun v => (P v.1, v.2))).

Apply value_collect, then sum term by term using nonnegative masses and onSet_group_mono or low_bit_irrel. For the group projection one may define P as identity on group > 7 to avoid a side condition on X. Both projections occur at phase zero. Thus for these steps the ordinary advance_bound and advance_ok in [HeavyCloseAdvance](https://github.com/bramcohen/shrincsplus-ring-golf/blob/aa5d12e5a/src/HeavyCloseAdvance2752.lean) can be used directly before the projection. Use the new layer for the next drop and the dual induction of HeavyGroupMajorant. There is no change to the loss recurrence.

## Fewer actions

First retain all idle moves unchanged. For activations only, if pending, combine modes 0 and 1. Both have next center i, the same extra flag, the same pending result for a given action and the same check. The Leave denominator depends on the source pending bit and rebate, hence also agrees. Their factors sum to 4 under rebate and 15 otherwise. Keep mode 2 separately. In the pair loop combine the two ordered cross-class products when present by adding their numerators. Both have added count one, the same Skip check and shift 96 before the common thinning shift.

In each case a combined term in the exact rational step is equal by distributivity to the two original terms with the common continuation factored out. The same holds for each packet price component, since these depend on the check and destination, unchanged within a pair of combined terms. Round each combined term upward once. This dominates the exact sum by nonnegativity. Use this local inequality in place of the corresponding scalar step bound, including at the closing pool. All count tests and discard rules persist. The idle exception matters because serves may change both eligibility and the Old test.

## Offline comparison

Each experiment uses the row and date order of HeavyGroupMajorant. The following are SHA256 digests of the raw center transcript, including line endings.

| Change from preceding row | H3 ticks | Emissions | Packed runs | Digest |
|---|---:|---:|---:|---|
| Move release projection to output |236773921|61256839|33578866|32530e74e562d6743e33ad4863226a8344d95b6f8d7aed0be32665c5312fbdc8|
| Clear low bit |236771465|52567472|28658337|a79629083015a7be78e9866a00f2f59520e57c0ae446f479ff6ca3d6514d1cbb|
| Combine activations and cross pairs |236771465|43470523|23157000|8542deb77412b13445085a5c0283f642be48ea089f326179bac19c8b7d376f33|

The last two experiments agree in charged ticks despite different transcripts. In the last experiment the endpoint comparisons and [HeavyLoadCuts](HeavyLoadCuts2752.md) charges are

|Width|n|C|Charged ticks|Packed runs|
|---:|---:|---:|---:|---:|
|16|30|19357683|77556355|3755584|
|32|31|5888280|67905905|3551814|
|16|33|2313675|34503545|2787875|
|32|36|181999|26247835|2821466|
|64|37|918|9807716|2215070|
|16|39|13562|13189220|2112118|
|16|45|93|181706|2108878|
|32|45|109|6268130|2115041|
|64|45|72|1111053|1689154|

This gives H3 at 225.8028650284 µG rounded up and total heavy at

    109 × 4002 / 4379 + (5284316 + 390492639 + 9286386 + 236771465) / 2^20
    = 711.7172638975… µG.

With 2061523 block opportunities the two-pass 4000 s limit requires 1031 blocks/s or 11579 runs/s including overhead. The 52000 and 19000 runs/s scenarios give 891 and 2438 seconds respectively. At 4200 runs/s it takes 11028 seconds rounded up. The worst group gives 3.59 GiB rounded up at 1 KiB/run before overhead. These planning figures still require kernel measurement.

The final experiment was repeated with checked Boost 512-bit weights in place of the standalone eight-word weights. Both the raw digest and all 1080 layer counter records agreed.

Run `python3 -I -B docs/reduction/scripts/heavy_projected.py` from the repository root with the same C++17 and Boost headers used by the original prefix generator. It combines the common evaluator through Activation with [the projected suffix](scripts/heavy_projected.inc) in a temporary directory. It checks the final digest, coverage, tick total, counters and rational heavy bill, which comes to 56344867949/79167488 µG. The counters describe scalar evaluation with packed opportunities counted, not a packed kernel benchmark.
