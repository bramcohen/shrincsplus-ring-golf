# Keep just the narrow root calculation

At 870cf656d the final consumer in Product.StepsR.Narrow has the
following type under the existing narrow rank hypothesis.

```lean
variable [Fact (RankStepHoldsNarrow sharedEBank)]
theorem rootCostV_chosen (k : Fin 3) (i : Fin 28) (h : Columns.chosen k i) :
    Columns.RootCostV k i
```

Keep its proof via rootCostV_product and chosen_not_aligned. To
eliminate the parallel broad rank calculation, prove the following
in StepsR.Narrow independently of the hypothesis.

```lean
theorem rootSet_piFinset_eq_coreSetFiber (k : Fin 3) {q : ℕ} (z : Reentry.Core k)
    (K : Finset (Fin q)) :
    Fintype.piFinset
      (Reentry.rootSet (Reentry.routeOf k)
        (Contacts.fromRoute (Reentry.coreWord k z)) K) =
      coreSetFiber k q z.1 K

theorem statusToMix_zero_eq_rsRoot {q : ℕ} (K : Finset (Fin q))
    (R : Fin 11 → Fin q → Reentry.Run) (j₀ : Fin q) (hK : K.card = j₀.val + 1) :
    statusToMix 0 (recStatus K R 0) = CellCommon.rsRoot j₀
```

For the first use extensionality in the assignment and then in the
index. Canonicity identifies the initial site value of each route
with its core value. Thus belonging to the root set coordinatewise
means exactly that the indices with core value z.1 form K. For the
second, recStatus_zero gives center precisely on K and free off K.
The center population is K.card and each of one, two, fresh and older
has empty support. Substituting hK in the five coordinates proves
the equality. These are exactly the two omitted-instance proofs in
StepsR8. Move their bodies into StepsR8N before rootCost_of_exactOffersOf.

In RootCostV2 and V3 every quota check and guard equality omits
the rank instance. Reuse the checks and guard rewrites unchanged.
For each nonaligned cell apply the narrow rootCostV_of_quota to
these witnesses and the same definitional quota equality. In V4
retain the fold and polynomial identities, edge conversion and
supported item comparison up to quota6_16_ok, all before the rank
variable. The exceptional cell uses the narrow supported variant
with exactly the existing supported comparison. Thus V2N through
V4N may carry the independent helpers locally and import only V1N.
No implication from narrow to broad rank is assumed.

Leave the old broad modules available for unrelated users. Conditional
on no independent consumer in the planned route, drop StepsR6 through
R8 (37,256 + 34,326 + 22,089 B) and RootCostV1 through V4
(2,804 + 10,720 + 9,311 + 8,477 B). Charge all added source in
the narrow copies including axiom queries. Check the final V5N root
on the queue and remeasure at integration.
