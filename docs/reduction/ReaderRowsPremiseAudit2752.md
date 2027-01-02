# The exact first marginal in RowsPremise

Review of 1.1.1.9 and its fifteen children at cd0c3acf1.
Use Uniform2752SecurityImages2752 and Uniform2752ReaderLogAssembly
at 53fba08db. ReaderAssembly2752 §3 gives the correct four
projections. Its pushforward calculation by itself proves a
distributional statement. The joint_fst field asks for equality
of **computations**. A pure constant and an independent uniform
bit followed by the same constant have the same law. The former
is a return and the latter has an oracle call at its root.
Thus equality of masses alone cannot prove this field.

## Use the graph of the observed decisions

Take the section variables D,Ut,Us,Ub,Uo of Log.physicalReader,
with the opens of Uniform2752SecurityImages2752 and
Short2755.Primary.RootGame.FitsCert for Tail, Branch and P.
Use the following construction in that section.

```lean
noncomputable def decisionRows : RowsPremise D Ut Us Ub Uo :=
  let B₀ := (Fin 412 → Prop) × (Tail → Prop) × (Branch → Prop) × (P → Prop)
  let record : RawTable × Experiment.Seed D → B₀ := fun k =>
    (fun t => (Ut k.1 k.2.1).W t k.2.2,
     fun s => (Us k.1 k.2.1).W s k.2.2,
     fun b => (Ub k.1 k.2.1).W b k.2.2,
     fun p => (Uo k.1 k.2.1).W p k.2.2)
  let K := avgKeys nu (Experiment.original D)
  { B₀ := B₀
    record := record
    bt := fun v => v.1
    bs := fun v => v.2.1
    bb := fun v => v.2.2.1
    bo := fun v => v.2.2.2
    rec_top := fun _ _ _ _ => Iff.rfl
    rec_suffix := fun _ _ _ _ => Iff.rfl
    rec_branch := fun _ _ _ _ => Iff.rfl
    rec_owner := fun _ _ _ _ => Iff.rfl
    B := B₀
    keep := id
    joint := (fun k => (k, record k)) <$> K
    joint_fst := by
      rw [Functor.map_map]
      change id <$> K = K
      exact id_map K
    rec_keep := by
      intro z hz
      rw [support_map] at hz
      obtain ⟨k, _, rfl⟩ := hz
      rfl }
```

The record is a tuple of the four evaluated W predicates,
including the same enabled and owner decisions as in the
installed rows. The equivalences hold even off support. The
space B only keeps those predicates and is a type without
a requested finite enumeration. Projection of the graph is
definitionally the identity on keys. The functor laws therefore
give the required equality at ProbComp, and support_map exposes
a graph point. This supplies exactly fields 1 through 15.
At the application use the three upper calls and the updated
owner call of ReaderSyntheticPrepared2752 §5. No property of a
second independent draw enters the construction.

## Coupling with the physical proof

On the actual preparation of ReaderJointAssembly2752 §1, map
each point z to (key z, record (key z)). For every test on the
pair, evaluate the test on the graph first. Applying the key
marginal identity of that section to this composite test gives
the law of the graph above. If the larger exposed physical
record is retained, project it to the four decisions. On a
given enabled successful upper cylinder the projection is
false by separation from all failed visits on that block.
On a failed singleton evaluate the zero test on its fixed
block. Disabled rows are false. At the owner retain the
complement of the first-decision bit at the actual carry
including its default. This gives record (key z) pointwise
under the stated placement and decision premises. The same
pair law follows by substitution.

The first construction supplies RowsPremise unconditionally
for any such rows. The physical projection and the comparison
and transfer obligations still require their own proofs.
In particular nothing here asserts that the comparison can
read an entire key, or that a support identity supplies
the law of the larger physical record.
