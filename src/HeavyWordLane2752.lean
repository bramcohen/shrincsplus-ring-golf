import HeavyWordMask2752
import HeavyWordStop2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Words
open Read

open Polynomial
variable {R : Type} (below : R → R → Fin 4 → Bool)

def missed (z y : R) (a d : Fin 5) : Mask :=
  univ.filter fun i => i.val < a.val ∨ d.val < i.val ∨ (i.val < d.val ∧ below z y i)

def permitted (I : Mask) (d : Fin 5) := ∀ i ∈ I, i.val ≠ d.val

def interval (I : Mask) (a d : Fin 5) := I.filter fun i => a.val ≤ i.val ∧ i.val < d.val

theorem pass_iff (z y : R) (a d : Fin 5) (I : Mask) (ad : a.val ≤ d.val) :
    I ⊆ missed below z y a d ↔
      permitted I d ∧ ∀ i ∈ interval I a d, below z y i = true := by
  simp only [Finset.subset_iff,missed,mem_filter,mem_univ,true_and,interval,permitted]
  constructor
  · intro h
    refine ⟨fun i hi => ?_,fun i hi => ?_⟩
    · have := h i hi
      omega
    · rcases h i hi.1 with e|e|e
      · omega
      · omega
      exact e.2
  · rintro ⟨p,h⟩ i hi
    have := p i hi
    by_cases lo : i.val < a.val
    · exact Or.inl lo
    by_cases up : d.val < i.val
    · exact Or.inr (Or.inl up)
    exact Or.inr (Or.inr ⟨by omega,h i ⟨hi,by omega,by omega⟩⟩)

def live (d : Fin 5) : ℕ := if d.val = 4 then 1 else 0

variable [Fintype R]

def lower (z : R) (J : Mask) : ℕ :=
  (univ.filter fun y => ∀ i ∈ J, below z y i = true).card

def term (z : R) (a d : Fin 5) (I : Mask) : Polynomial ℕ :=
  if permitted I d then
    C (multiplicity a d * lower below z (interval I a d)) * X^live d
  else 0

theorem one_exit (z : R) (a d : Fin 5) (I : Mask) :
    (∑ y : R, multiplicity a d •
      (if I ⊆ missed below z y a d then (X : Polynomial ℕ)^live d else 0)) =
      term below z a d I := by
  by_cases ad : a.val ≤ d.val
  · by_cases p : permitted I d
    · simp only [fun y => pass_iff below z y a d I ad,p,true_and,term,if_true,nsmul_eq_mul,mul_ite,mul_zero]
      rw [← sum_filter,sum_const]
      rw [nsmul_eq_mul,Polynomial.C_eq_natCast]
      simp only [lower,Nat.cast_mul,Nat.cast_id]
      ring
    · simp [fun y => pass_iff below z y a d I ad,p,term]
  · have e : multiplicity a d = 0 := by
      simp [multiplicity,show d.val ≠ 4 by omega,ad]
    simp [e,term]

#print axioms pass_iff
#print axioms one_exit
end Words
end
end Uniform2752.Heavy.Middle
