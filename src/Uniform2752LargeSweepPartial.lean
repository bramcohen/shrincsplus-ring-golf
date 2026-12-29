import Uniform2752LargeSweepTails
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X] {n : ℕ}

/-- Every head chooses an available tail, with no tail chosen twice. -/
def partialMatching (A : Finset X) (f : Fin n → Option X) : Prop :=
  distinct f ∧ ∀ i x, f i = some x → x ∈ A

theorem partial_none (A : Finset X) (f : Fin n → Option X) :
    partialMatching A (Fin.cons none f) ↔ partialMatching A f := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨fun i j x hi hj => Fin.succ_injective _ (d i.succ j.succ x ?_ ?_),?_⟩
    · simpa using hi
    · simpa using hj
    · intro i x hx
      exact h i.succ x (by simpa using hx)
  · rintro ⟨d,h⟩
    constructor
    · intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp
      exact fun hi hj => d _ _ x hi hj
    · intro i
      cases i using Fin.cases <;> simp
      exact h _

theorem partial_some (A : Finset X) (a : X) (f : Fin n → Option X) :
    partialMatching A (Fin.cons (some a) f) ↔ a ∈ A ∧ partialMatching (A.erase a) f := by
  constructor
  · rintro ⟨d,h⟩
    refine ⟨h 0 a (by simp),fun i j x hi hj => Fin.succ_injective _ (d i.succ j.succ x ?_ ?_),?_⟩
    · simpa using hi
    · simpa using hj
    · intro i x hx
      refine mem_erase.mpr ⟨?_,h i.succ x (by simpa using hx)⟩
      rintro rfl
      exact Fin.succ_ne_zero i (d _ _ x (by simpa using hx) (by simp))
  · rintro ⟨ha,d,h⟩
    constructor
    · intro i j x
      cases i using Fin.cases <;> cases j using Fin.cases
      · intros; rfl
      · rename_i j
        simp only [Fin.cons_zero,Fin.cons_succ,Option.some.injEq]
        rintro rfl hj
        exact False.elim ((mem_erase.mp (h j _ hj)).1 rfl)
      · rename_i i
        simp only [Fin.cons_zero,Fin.cons_succ,Option.some.injEq]
        rintro hi rfl
        exact False.elim ((mem_erase.mp (h i _ hi)).1 rfl)
      · rename_i i j
        simp only [Fin.cons_succ]
        exact fun hi hj => congrArg Fin.succ (d i j x hi hj)
    · intro i x hx
      cases i using Fin.cases with
      | zero => simp at hx; exact hx ▸ ha
      | succ i => exact (mem_erase.mp (h i x (by simpa using hx))).2

#print axioms partial_some
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
