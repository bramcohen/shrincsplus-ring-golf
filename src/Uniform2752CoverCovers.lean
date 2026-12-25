import Uniform2752CoverPlug

/-! Built in isolation before landing. The `covers` inclusion of `CoverPlugSpec`.

Statement (`CoversIncl`): a failure of the join tail of lower tree `i` is either a shortage at a
charged site, or two distinct addresses SELECTED BY THE REAL JOIN that carry equal packed values,
at a charged site or at a full join.

What is a set-level fact, and proved here: (1) given `SelectorViewOnly` (the real selection of each
join is the model's `seen` applied to the view), `CoversIncl` is exactly the `covers` field of
`CoverPlugSpec` (`covers_of_incl`); (2) `CoversIncl` follows from a join-wise statement
(`JoinTailFacts`) by a union over `sites i ⊕ Φ` (`coversIncl_of_facts`).

NOT a set-level fact, kept as the named fields of `JoinTailFacts`: that `fail` (an abstract
predicate in `CoverPlugSpec`, e.g. `(row j.succ).short`) is a failure at some join (`tail`), and
that a join which fails outside `short` has two selected addresses with equal packed values
(`site_bad`, `full_bad`). These need the real tree construction, which main does not contain. The
incomplete-block remainder of `JoinTails.Cover` is not needed here: `Reads.cover` absorbs it
through `Reads.short_or_incomplete`. -/

namespace Uniform2752.CoverCovers
open Uniform2752.LowClash Uniform2752.JoinTails Uniform2752.Trees
set_option autoImplicit false
noncomputable section
open scoped Classical

section Statement
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3} {Φ : Type} [Fintype Φ]

/-- The addresses the real joins select, for each sample `g`: the `2 * n` selected addresses of
each charged site and of each full join. -/
structure RealSel (s : Uniform2752.LowClash.CoverPlugSpec X i Φ) where
  site : (j : sites i) → (X → BitVec 256) → Fin 2 × Fin (s.x j).n → Fin (s.x j).pool.count
  full : (f : Φ) → (X → BitVec 256) → Fin 2 × Fin (s.rf f).n → Fin (s.rf f).pool.count

/-- The real selection of every join depends on the sample only through the view of its pool
(the answers outside the pool and the high bits of the pooled answers), i.e. it is the model's
`seen` applied to `pool.view g`. -/
def SelectorViewOnly (s : Uniform2752.LowClash.CoverPlugSpec X i Φ) (r : RealSel s) : Prop :=
  (∀ (j : sites i) (g : X → BitVec 256), r.site j g = (s.x j).seen ((s.x j).pool.view g)) ∧
  (∀ (f : Φ) (g : X → BitVec 256), r.full f g = (s.rf f).seen ((s.rf f).pool.view g))

/-- Two distinct addresses selected by the real charged site `j` carry equal packed values. -/
def RealSel.siteClash {s : Uniform2752.LowClash.CoverPlugSpec X i Φ} (r : RealSel s)
    (j : sites i) (g : X → BitVec 256) : Prop :=
  ∃ a b : Fin 2 × Fin (s.x j).n, r.site j g a ≠ r.site j g b ∧
    s.val j g (r.site j g b) = s.val j g (r.site j g a)

/-- Two distinct addresses selected by the real full join `f` carry equal packed values. -/
def RealSel.fullClash {s : Uniform2752.LowClash.CoverPlugSpec X i Φ} (r : RealSel s)
    (f : Φ) (g : X → BitVec 256) : Prop :=
  ∃ a b : Fin 2 × Fin (s.rf f).n, r.full f g a ≠ r.full f g b ∧
    s.fval f g (r.full f g b) = s.fval f g (r.full f g a)

/-- In words: every failure of the join tail of tree `i` is a shortage at a charged site, or two
distinct addresses selected by one real join (charged site or full join) with equal packed values.
(The incomplete-block remainder is charged separately by `Reads.cover`.) -/
def CoversIncl (s : Uniform2752.LowClash.CoverPlugSpec X i Φ) (r : RealSel s) : Prop :=
  ∀ g : X → BitVec 256, s.fail g →
    (∃ j : sites i, (s.x j).short g) ∨
      ((∃ j : sites i, r.siteClash j g) ∨ ∃ f : Φ, r.fullClash f g)

end Statement

section FromSpec
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3} {Φ : Type} [Fintype Φ]
  {s : Uniform2752.LowClash.CoverPlugSpec X i Φ} {r : RealSel s}

theorem siteClash_iff (h : SelectorViewOnly s r) (j : sites i) (g : X → BitVec 256) :
    r.siteClash j g ↔ (s.x j).realClash (s.val j) g := by
  have e := h.1 j g
  unfold RealSel.siteClash Uniform2752.JoinTails.Reads.realClash
  rw [e]

theorem fullClash_iff (h : SelectorViewOnly s r) (f : Φ) (g : X → BitVec 256) :
    r.fullClash f g ↔ (s.rf f).realClash (s.fval f) g := by
  have e := h.2 f g
  unfold RealSel.fullClash Uniform2752.LowClash.FullReads.realClash
  rw [e]

/-- With `SelectorViewOnly`, `CoversIncl` is the `covers` field of `CoverPlugSpec`. -/
theorem covers_of_incl (h : SelectorViewOnly s r) (hc : CoversIncl s r) :
    ∀ g : X → BitVec 256, s.fail g → (∃ j : sites i, (s.x j).short g) ∨
      ((∃ j : sites i, (s.x j).realClash (s.val j) g) ∨
        ∃ f : Φ, (s.rf f).realClash (s.fval f) g) := by
  intro g hg
  rcases hc g hg with hs | hj | hf
  · exact Or.inl hs
  · obtain ⟨j, hj⟩ := hj
    exact Or.inr (Or.inl ⟨j, (siteClash_iff h j g).mp hj⟩)
  · obtain ⟨f, hf⟩ := hf
    exact Or.inr (Or.inr ⟨f, (fullClash_iff h f g).mp hf⟩)

/-- The join-wise statement that, with the union below, gives `CoversIncl`. Not provable from
main (the real tree is not there): `fail` is abstract in `CoverPlugSpec`. `bad a g` reads "join
`a` fails on `g`". -/
structure JoinTailFacts (s : Uniform2752.LowClash.CoverPlugSpec X i Φ) (r : RealSel s) where
  bad : (sites i ⊕ Φ) → (X → BitVec 256) → Prop
  /-- A failure of the join tail is a failure at some join. -/
  tail : ∀ g : X → BitVec 256, s.fail g → ∃ a, bad a g
  /-- A charged site that fails is short, or has two selected addresses with equal values. -/
  site_bad : ∀ (j : sites i) (g : X → BitVec 256), bad (Sum.inl j) g →
    (s.x j).short g ∨ r.siteClash j g
  /-- A full join that fails (no shortage is charged there) has such a clash. -/
  full_bad : ∀ (f : Φ) (g : X → BitVec 256), bad (Sum.inr f) g → r.fullClash f g

theorem coversIncl_of_facts (F : JoinTailFacts s r) : CoversIncl s r := by
  intro g hg
  obtain ⟨a, ha⟩ := F.tail g hg
  cases a with
  | inl j =>
    rcases F.site_bad j g ha with hs | hc
    · exact Or.inl ⟨j, hs⟩
    · exact Or.inr (Or.inl ⟨j, hc⟩)
  | inr f => exact Or.inr (Or.inr ⟨f, F.full_bad f g ha⟩)

end FromSpec

#print axioms siteClash_iff
#print axioms fullClash_iff
#print axioms covers_of_incl
#print axioms coversIncl_of_facts

end
end Uniform2752.CoverCovers
