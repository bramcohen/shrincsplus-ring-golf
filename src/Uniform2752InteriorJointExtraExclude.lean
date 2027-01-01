import Uniform2752InteriorJointPrefixNames
import Uniform2752InteriorJointExitInterval

/-! JointPrefixNames2752, earlier extras. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
open Finset Labels.Replay
set_option autoImplicit false

variable {ι Λ : Type} [DecidableEq Λ]

structure ExtraAt (tape : Tape Λ) (target : ℕ → Fin 2049) (a s : ℕ) (l : Λ) : Prop where
  low : a ≤ s
  high : s < a+4
  site : Ordinary tape target s (tape.pos l s)
  enters : tape.pos l (s+1) = target (s+1)

variable {tape : Tape Λ} {target : ℕ → Fin 2049} {a s t : ℕ} {l r : Λ}

theorem ExtraAt.apart (x : ExtraAt tape target a s l) (y : ExtraAt tape target a t r)
    (early : s < t) : l ≠ r := by
  intro e
  subst r
  have := x.low
  have := y.high
  exact y.site.excludes x.enters (by omega) (by omega) rfl

theorem extraExclude (C : Finset Λ) (X : Finset ι) (date : ι → ℕ) (lab : ι → Λ)
    (center : centered tape target a C) (now : ExtraAt tape target a s l)
    (prev : ∀ x ∈ X, ExtraAt tape target a (date x) (lab x))
    (ties : ∀ x ∈ X, ∀ y ∈ X, date x = date y → lab x = lab y → x = y)
    (earlier : ∀ x ∈ X, date x < s ∨ date x = s ∧ lab x ≠ l) :
    (C ∪ X.image lab).card = C.card + X.card ∧ l ∉ C ∪ X.image lab := by
  have fresh : ∀ t r, ExtraAt tape target a t r → r ∉ C := by
    intro u i hit mem
    have := hit.high
    exact hit.site.excludes (center i mem) hit.low (by omega) rfl
  constructor
  · have dis : Disjoint C (X.image lab) := by
      refine disjoint_left.mpr ?_
      intro i hi mem
      obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
      exact fresh _ _ (prev x hx) hi
    rw [card_union_of_disjoint dis]
    have inj : Set.InjOn lab ↑X := by
      intro x hx y hy eq
      rcases lt_trichotomy (date x) (date y) with h|h|h
      · exact ((prev x hx).apart (prev y hy) h eq).elim
      · exact ties x hx y hy h eq
      · exact ((prev y hy).apart (prev x hx) h eq.symm).elim
    rw [card_image_of_injOn inj]
  intro mem
  rcases mem_union.mp mem with h|h
  · exact fresh _ _ now h
  obtain ⟨x,hx,eq⟩ := mem_image.mp h
  rcases earlier x hx with e|e
  · exact (prev x hx).apart now e eq
  · exact e.2 eq

#print axioms ExtraAt.apart
#print axioms extraExclude
end Short2755.Primary.RootGame.Alias29.Contacts.BandOrder
