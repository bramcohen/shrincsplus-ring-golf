# Fixed records and the padded factory population

The key used in the private record, the key indexing the tag law and
the key of a column have different types. Here are their choices for
the logged reader. Use the ReaderMeasure files at `0254befc1` on
`bramcohen/astra-w22-nonce` and the linked main definitions.

## Four functions

In Uniform2752.Reuse.Mask with the opens of
[ReaderRowsLog](../../src/Uniform2752ReaderRowsLog.lean) use

```lean
open LogRows
noncomputable def recorded_factors {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D) :
    RowFactors (D := D) (fun _ => ())
      (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C)
      (fun _ _ => Ub₀ hb C) (fun _ _ => Uo₀ hb C)
```

Apply [fixedFactors](../../src/Uniform2752ReaderRecord.lean) to these
four row values. The representative maps unit to secret zero. All
four equalities are reflexive because hb and C have already been
fixed before introducing the raw table and secret. The owner row can
still depend on the input array via rec0 and the leaf block. In
[LogReader.ofRecord](../../src/Uniform2752ReaderLogRecord.lean) take
FineRecord D Unit and fineMap D (fun _ => ()). Equality of the second
components, evaluated at the subtype element for any required cell,
recovers its value. The first projections are equal trivially.

For a Factory f put hb = f.policy.hb and C = f.policy.norm. In
ReaderMeasureFoot2752 this is Owner.normalized, which replaces
ownerExitOne by the first-exit predicate at the given entry. Apply
this same C to all four rows. ReaderMeasureMask2752.failure uses
exactly those functions. The result does not turn an exit theorem
about the unnormalized owner into one about C. That interface still
needs the appropriate owner proof.

## The common book

Let m = f.direct.pad.common and n = Q − 6. Take the exterior base
draw base D coin, with fullTree = Block.finish (D → Ans). In
ReaderMeasurePadding2752, pad keeps data, plan, options, opening and
tree. Its genuine answers use only the left injection of the spare
array on ↥D ⊕ ↥f.direct.pool. ReaderMeasureDirect2752.common uses
spare of this entire sum at each column. In particular it would be
wrong to count just the left array in the uniform population.

ReaderMeasureFactory2752.direct builds those five fields using the
service at f.takeRecord i. The data constructor is Snapshot.data in
ReaderMeasureFamilies2752, with the eleven inputs of Visits. Its
middle proofs follow from variable_selection, fixed_membership,
avoid and unique for Examined. The upper domain is actualUpper of
keep, and live follows by congruence of operand along the physical
packet equality. These are constructor reductions given a service.
Choosing the service and proving that its values agree with the
installed record remain separate obligations.

Now m.book is f.direct.pad.book definitionally. Apply Factory.rows n
from ReaderMeasureLaw2752 with the placement's copies. This supplies
LocalRows for [RowGate](RowGate2752.md) on exactly that book. The
source of ReaderMeasureSource2752 has type Leaves (TagLaw.Key D)
(m.book.space.Leaf n). Thus the tag key is RawTable × Experiment.Seed D
with classical decidable equality and the finite support is the leaf
type. [Leaves.tags](../../src/Uniform2752ReaderTagSupport.lean) keeps
this support and separately sets B to the dependent sum of live leaves
and selector outcomes. The key at a column is still key a s.

## Changing the idle slot

Use the namespace and opens of
[ReaderGrid](../../src/Uniform2752ReaderGrid.lean).

```lean
theorem grid_change_idle {K Z Ω : Type} [Fintype Z] [DecidableEq K]
    [Fintype Ω] [Nonempty Ω] (F : K → Failures) (T : Tags K Z)
    (Q : ℕ) (z z' : Option T.B → Slot (Q-2))
    (hu : ∀ k, T.live k → usable (F k)) (Us : Ω → Prop)
    (X fee : PairValues Ω) (η : Ω → Fin (2^128) → Fin (2^128) → Prop)
    (same : ∀ b, z (some b) = z' (some b))
    (h : GridBounds F T Q z hu Us X fee η) :
    GridBounds F T Q z' hu Us X fee η
```

Keep h.count and h.path verbatim. For source compare the two sums
term by term. Unfold [restAt](../../src/Uniform2752ReaderTags.lean)
at b. Its only use of z is the single slot z (some b). Apply congruence
of the entire function of this slot to same b, including the match on
service and the selected decoder. This proves equality of the sums
and transports h.source.

For [Log.slots](../../src/Uniform2752ReaderLogAssembly.lean) with any
two defaults the hypothesis holds by reflexivity. Thus one source
proof on the same population suffices for all defaults. In fact one
can fix the active slot function first and prove the source inequality
directly with a universally quantified default. Neither construction
changes X, fee or η. The idle service is none by reduction and
PhysicalTag.paid on machinePrograms SignerLog.sub supplies Four for
each active slot. Construction of the panels is still required.
