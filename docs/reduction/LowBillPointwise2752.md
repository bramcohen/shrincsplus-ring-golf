# Extract one load or any subset of the retained checks

Use the Joint2752 namespace and opens of SourceFinalCheck2752 at
275c88ebb. These are paper statements for §6.1, including the three
q = 6 rows of [LowBillPremises](LowBillPremises2752.md). None needs
a successful computation on all 28 loads.

```lean
theorem finalWidths_check (t : Fin 28) :
    finalWidths t = checkWidths t

theorem finalWidths_iff (t : Fin 28) :
    finalWidths t = true ↔ ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i

theorem finalRow_pointwise (t : Fin 28) :
    finalRow t = true ↔
      (3 ≤ t.val+1 → directNat t * 2^512 ≤ directLimit t * directDen t) ∧
      (6 ≤ t.val+1 → ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i)

theorem finalSubset_iff (xs : List (Fin 28)) :
    xs.all finalRow = true ↔
      (∀ t ∈ xs, 3 ≤ t.val+1 → directNat t * 2^512 ≤ directLimit t * directDen t) ∧
      (∀ t ∈ xs, 6 ≤ t.val+1 → ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i)
```

Open Radius.Reuse.Later.Walk2752.Source2752 as in SourceNatural2752
for the direct comparison. For the first identity unfold finalWidths,
checkWidths and separateWalk only. Both sides apply SourceTriple2752.check
with the identical three limits. The last arguments use the identical
load, sixRows, tables, protectedWeights and setup. Rewrite the score by
finalUnion_eq, scanUnion_eq, selectedUnion_eq, adaptiveUnion_eq,
RetainPacked2752.LaneFold.laneUnion_eq and
RetainPacked2752.Content.shiftUnion_eq in this order. The result is
unionScore, with no need to evaluate any table or decide either load
threshold. The second assertion follows by checkWidths_iff.

For the third assertion unfold finalRow and split Boolean conjunction
with Bool.and_eq_true. An if with guard P, Boolean body b and default
true succeeds exactly when P implies b = true, by cases on P. In the
first conjunct use the specification of decide and rewrite zeroNat to
directNat using the following chain of equalities, each named after
its left side with suffix _eq.

    zeroNat → sliceNat → wordNat → quickNat → fusedNat → reducedNat
            → packedNat → jointNat → pooledNat → directNat

The second conjunct uses finalWidths_iff. Apply List.all_eq_true and
distribute universal quantification over the conjunction for the last
statement. Repeated indices are harmless, and the empty list gives
two vacuous statements. A collection of passing subsets gives the full
comparison families only if their union covers the active indices for
each family. The direct requirement starts three loads earlier.

In particular, given finalWalkProbe, specialize finalWidths_iff at
t = 5 and take its forward implication at each width. A separate older
diagnostic pilotWalk in SourcePilotWalk2752 states checkWidths 5 = true
directly, so checkWidths_iff alone suffices given that diagnostic.
SourceLean2752 describes it as unvalidated. Neither argument turns a
diagnostic into evidence of successful kernel reduction. At t = 2,
finalDirectProbe and finalRow_pointwise give the direct comparison,
with the Walk implication vacuous. At t = 5 a successful Walk probe
alone does not supply the direct comparison.
