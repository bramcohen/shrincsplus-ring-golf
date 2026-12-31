# What the installed observation actually requires

This sharpens the adoption condition in FoldReview2752. For the
installation in Uniform2754ImagesFill and the raw-independent rows
of Reader2752, the proposed InstalledRowsPremise is equivalent to
all four decisions ignoring the secret key at every fixed answer
table. This holds for **every** exposed subset, even the whole
domain, and every key law. It neither supplies nor follows from the
intended physical exposure argument in UpperLaw §5.1.

## Statements

In Uniform2752.ExposedRows at f2a8c055ff, open ShrincsGolf,
OracleComp, OracleComp.EvalDist and Alias29.U2754.Images.

```lean
theorem refill (D : Finset Query) (s : BitVec 128)
    (cover : ∀ a, request s a ∈ D) (y : D → BitVec 256) :
    install s D cover (gather (y ∘ select s D cover)) y = y

theorem installed_iff {At As Ab Ao : Type} (D : Finset Query)
    (seed : SecretKey → BitVec 128)
    (cover : ∀ k a, request (seed k) a ∈ D)
    (exposed : Set D)
    (law : ProbComp (RawTable × (SecretKey × (D → BitVec 256))))
    (T : SecretKey → At → (D → BitVec 256) → Prop)
    (S : SecretKey → As → (D → BitVec 256) → Prop)
    (B : SecretKey → Ab → (D → BitVec 256) → Prop)
    (O : SecretKey → Ao → (D → BitVec 256) → Prop) :
    Nonempty (InstalledRowsPremise RawTable (BitVec 256) At As Ab Ao D
      (fun r k => install (seed k) D (cover k) r) exposed law
      (fun _ => T) (fun _ => S) (fun _ => B) (fun _ => O)) ↔
    ∀ k l y, (∀ t, T k t y ↔ T l t y) ∧ (∀ s, S k s y ↔ S l s y) ∧
      (∀ b, B k b y ↔ B l b y) ∧ (∀ p, O k p y ↔ O l p y)
```

For refill let ρ be gather of y on the selected addresses. Applying
gather to the installed answers on those addresses gives ρ by
read_installed. By gather_bij injectivity they agree with y there.
Elsewhere use untouched. Fix y and take x=y in each proposed row
equation. The mixed table equals y. For each key separately choose
ρ as in refill. Every right side now uses the same obs y and y.
Since ρ does not enter the left sides, these decisions are equal
across keys. This does not require the chosen pairs to be sampled.

Conversely let both observation and auxiliary record have type Unit.
Use constant maps, pair each key draw with unit and evaluate each
predicate by universal quantification over keys on its supplied
residual table. By key independence this is equivalent to evaluation
at the actual key. The first marginal follows by functor composition.
Thus even the empty observation works when the premise holds.

## Counterexample and replacement

With a single top address, let the top predicate test equality to
one of two distinct keys and let the other three predicates be
constant. No exposed subset works. This is an interface test, not
a claim that the chosen physical rows realize those predicates.

Use the actual physical preparation and its fixed record B from
UpperLaw §5.1. Require the four *evaluated* decisions at the source
table to be decoded from the same B used in the comparison, on
every supported draw. The joint law and decoder are fixed inputs.
A decoder cannot take the residual table unless those coordinates
are separately justified. For every off-support argument keep the
four evaluated predicates themselves as the canonical decision
record. The support equality then identifies the two records on the
draw, exactly the role of evalSPMF_joint_eq_of_exposed_prep. This
keeps the useful physical comparison and avoids asserting a
universal reconstruction of key-dependent rows from installed cells.
