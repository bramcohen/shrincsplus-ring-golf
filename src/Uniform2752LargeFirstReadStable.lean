import Uniform2752RetainedPrefixPriorCount
import Uniform2752RetainedPrefixOrder
import Uniform2752RetainedPrefixGroupRank

/-! A tie breaker fixed on each group prevents changes to unrelated
parts of the visit set from changing deductions inside that group. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [Fintype X] (f tie : X → ℕ)

def stableKey (x : X) := f x * (univ.sup tie + 1) + tie x

theorem stable_strict {x y : X} (lt : f x < f y) :
    stableKey f tie x < stableKey f tie y := by
  have bound := le_sup (s := univ) (f := tie) (mem_univ x)
  have le := Nat.mul_le_mul_right (univ.sup tie + 1) (show (f x).succ ≤ f y from lt)
  rw [Nat.succ_mul] at le
  unfold stableKey
  omega

def stableOrder := (enumerate (stableKey f tie)).choose

theorem stable_sorted : Monotone (fun i => f (stableOrder f tie i)) := by
  intro i j hij
  exact le_of_not_gt fun bad => (stable_strict f tie bad).not_ge
    ((enumerate (stableKey f tie)).choose_spec hij)

variable [Fintype Y] (i : Y → X) (g : Y → ℕ)
    (same : ∀ y, f (i y) = g y)
    (index : ∀ y, tie (i y) = (Fintype.equivFin Y y).val)

def localKey (y : Y) := stableKey g (fun z => (Fintype.equivFin Y z).val) y

theorem stable_iff (x y : X) :
    stableKey f tie x < stableKey f tie y ↔
      f x < f y ∨ (f x = f y ∧ tie x < tie y) := by
  rcases lt_trichotomy (f x) (f y) with h|h|h
  · exact iff_of_true (stable_strict f tie h) (Or.inl h)
  · simp [stableKey,h]
  exact iff_of_false (stable_strict f tie h).not_gt (by omega)

theorem local_injective : Function.Injective (localKey g) := by
  intro a b eq
  apply (Fintype.equivFin Y).injective
  apply Fin.ext
  have left := mt (stable_iff g (fun z => (Fintype.equivFin Y z).val) a b).mpr (not_lt.mpr eq.ge)
  have right := mt (stable_iff g (fun z => (Fintype.equivFin Y z).val) b a).mpr (not_lt.mpr eq.le)
  omega

include same index in
theorem local_order (a b : Y) :
    number (stableOrder f tie) (i a) < number (stableOrder f tie) (i b) ↔
      localKey g a < localKey g b := by
  have key (x y) : stableKey f tie (i x) < stableKey f tie (i y) ↔ localKey g x < localKey g y := by
    simp only [localKey,stable_iff,same,index]
  have mono : Monotone (fun z => stableKey f tie (stableOrder f tie z)) :=
    (enumerate (stableKey f tie)).choose_spec
  have weak (x y) (le : number (stableOrder f tie) (i x) ≤ number (stableOrder f tie) (i y)) :
      stableKey f tie (i x) ≤ stableKey f tie (i y) := by
    simpa only [Equiv.apply_symm_apply] using mono
      (show (stableOrder f tie).symm (i x) ≤ (stableOrder f tie).symm (i y) from le)
  constructor
  · intro lt
    apply lt_of_le_of_ne
    · exact le_of_not_gt fun h => (weak a b lt.le).not_gt ((key b a).mpr h)
    · intro eq
      obtain rfl := local_injective g eq
      exact lt_irrefl _ lt
  · intro lt
    exact lt_of_not_ge fun h => (weak b a h).not_gt ((key a b).mpr lt)

#print axioms local_order
include same index in
theorem local_before [DecidableEq X] [DecidableEq Y] (inj : Function.Injective i)
    (R : Finset Y) (y : Y) :
    (beforeSet (number (stableOrder f tie)) (R.image i) (i y)).card =
      (beforeSet (localKey g) R y).card := by
  rw [← card_image_of_injective _ inj]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp a
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,(local_order f tie i g same index z y).mp b⟩)
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ a,(local_order f tie i g same index z y).mpr b⟩

#print axioms local_before
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
