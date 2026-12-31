# The 23 active loads and 69 width conditions

At e1a7cf9c0 in the Joint2752 namespace of SourceFinalCheck2752 use

```lean
def activeWidth (k : Fin 23) : Fin 28 := ⟨k.val + 5, by omega⟩
def widthBatch : Bool := (List.finRange 23).all (fun k => finalWidths (activeWidth k))
theorem finalWidths_iff (t : Fin 28) :
    finalWidths t = true ↔ ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i
theorem widthBatch_iff : widthBatch = true ↔ WalkChecks
theorem widthBatch_sound (h : widthBatch = true) : WalkNumerators
```

For fixed t, keep the same ledger, tables, protected weights and
source cuts in all five equalities. Rewrite finalUnion to scanUnion,
then selectedUnion, adaptiveUnion, laneUnion and shiftUnion, then
apply shiftUnion_eq. This is exactly the input to checkWidths by
the definition of separateWalk. The existing checkWidths_iff extracts
the three scalar bounds and conversely packs them. This step is
local to t and uses no success of the direct comparison at t.

For k from 0 through 22 the index k+5 is below 28 and has load k+6.
Conversely an eligible t satisfies 5 ≤ t.val ≤ 27, so t.val−5 is
below 23 and adding five recovers t.val. These two maps are inverse
on the indicated ranges. The all over finRange 23 is therefore
equivalent to requiring the same three inequalities at every eligible
t. The expression singleWalk is the left hand side in WalkChecks
by definition. Apply walk_checked to conclude WalkNumerators.

This addresses only the shared implication for StepCensus 6.1.3.2.
It neither discharges the 23 checks nor bounds their CPU time. In
particular the existing pilot at index 5 checks load 6 only. A
batch starting at index 6 instead would omit that load and need
an index outside Fin 28 for its final entry.
