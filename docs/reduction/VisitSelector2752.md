# Which failed visits can be installed without changing successes

Use the namespace and opens of R3uCalls2752 at
`bramcohen/astra-w17-reader-calls` `a4561e219`. The question is
whether all actual failed visits can be installed as zeros for a fixed
successful cylinder family. The answer depends only on the selector,
without having to identify its selected output.

## Local characterization

```lean
variable {J : Type} {l : ℕ} (a : Paid J l)
    (run : Tri l → Fin (newCT (l+1)) → (J → Ans) → Prop)

theorem separate_iff_none :
    SeparateFrom a run ↔
    ∀ t c v, run t c v → (a.successes t c).select v = none

theorem exact_zeros_iff :
    (∃ b : Paid J l, b.successes = a.successes ∧ b.zero = run) ↔
    ∀ t c v, run t c v → (a.successes t c).select v = none

theorem filtered_iff :
    (a.recorded run).zero = run ↔ ∀ t c v, run t c v → a.zero t c v
```

Unfold Cylinders.select in the forward direction of separate_iff_none.
If some witness exists, take its output o, cylinder r, success proof
and matchesBlock proof. SeparateFrom applied to these contradicts
run. Otherwise the dependent conditional gives none. Conversely, given a matching success and run, apply the right
side to get select v = none. Unfold select there. The witness
⟨o,r,good,same⟩ selects the positive branch by dif_pos, contradicting
disjointness of some and none. Cylinders.common would identify any
two matching success records and outputs, but this proof needs
only existence.

For exact_zeros_iff take b.separate and rewrite the projections using
the two equalities, giving SeparateFrom a run. Apply the equivalence
just proved. In reverse, let sep be the separation proof from that
equivalence and choose a.withZeros run sep. Both equations hold by
reduction. This b is unique by paid_ext on the two projections.

For filtered_iff, the left predicate at each argument is a.zero t c v
conjoined with run t c v. Substitute the function equality into a
proof of run and project the first conjunct. Conversely use funext
three times and propext. The two maps are second projection and
adjoining the supplied first conjunct.

## Installation at three levels

```lean
variable {D : Finset Query} (C : Calls D)

theorem visits_iff_none :
    SeparateVisits C ↔
      (∀ d t c v, paidVisit (D := D) (0,0,0,d) .ht2 t c v →
        ((C.ht2 d).successes t c).select v = none) ∧
      (∀ s t c v, paidVisit (D := D) (0,0,s) .ht1 t c v →
        ((C.ht1 s).successes t c).select v = none) ∧
      (∀ b t c v, paidVisit (D := D) (0,b) .ht0 t c v →
        ((C.ht0 b).successes t c).select v = none)
```

Apply separate_iff_none pointwise to the top, suffix and branch
fields of SeparateVisits. In reverse construct the three fields
by its reverse implications. Use one proof sep of SeparateVisits C
to set C' = sep.calls throughout. For each affected row, zero is
definitionally paidVisit and successes are unchanged. The theorem
sep.visits.records gives RecordedZeros C' via recorded_of_visit.
For hb : Bank.book ⊆ D apply recordedTop, recordedSuffix and
recordedBranch to this **one** proof. These supply the three
UpperFacts families on C'. The unchanged ht3 and success projections
give the same rec0 by reduction and sep.owner hb preserves Uo₀.
The actual failure rows must be formed at C' as well.

The remaining concrete obligation is precise. For an arbitrary
Launch and Entry satisfying the fullBlock, address, target and
TaggedLeaf fields of paidVisit, show that a matching successful
cylinder forces the PC of treeRun to be successPC. Equivalently
use the three displayed negative tests on failed visits. For the
converse equivalence, if successPC fails then the supplied launch
and entry form a paidVisit, ruling out the matching success by
separate_iff_none. This check requires the physical interpretation
of the successful cylinders and the same input block.

In particular the fact that physicalCalls C admits RecordedZeros
does not by itself prove the corresponding assertion on an installed
family covering all failures. For a one-point abstract input, take
an empty successful family, old zero constantly false and run
constantly true. Separation holds, yet the conjunction in filtered_iff
is false on the only input. This example concerns the filtering rule,
without asserting that an actual machine has a failed visit on every
block. Do not use the empty family as a supplier of physical successes.
