import ReaderMeasureSpace2752

/-! FF on arbitrary unions of fine classes with the same free set.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf Alias29.Shortage Finset
open Alias29.U2752.Coupled (Cells)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 550

abbrev Assignment (n : ℕ) := Σ N : Finset Query, Words N × Tape n

theorem pair_card (N : Finset Query) (n : ℕ) :
    Fintype.card (Words N × Tape n) = (2^256)^(N.card+n) := by
  simp only [Words,Tape,Cells,Ans,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe,Fintype.card_bitVec,pow_add]

theorem pick_pair (N : Finset Query) (n : ℕ) (z : Words N × Tape n) (c : ℚ) :
    (∑ y : Words N × Tape n,
      if (⟨N,y⟩ : Assignment n) = ⟨N,z⟩ then c else 0) = c := by
  rw [sum_eq_single z]
  · exact if_pos rfl
  · intro y _ ne
    exact if_neg (fun e => ne (eq_of_heq (Sigma.mk.inj e).2))
  · simp

namespace Space
variable (s : Space) (n : ℕ)
def assignment (b : s.Leaf n) : Assignment n := ⟨s.cells b.1,b.2⟩

theorem class_mass (P : s.Fine → Prop) :
    (∑ b : s.Leaf n, if P b.1 then s.wt n b else 0) =
      ∑ i, if P i then s.price i else 0 := by
  simpa only [mul_ite,mul_one,mul_zero] using s.group n (fun i => if P i then 1 else 0)

theorem ff (P : s.Fine → Prop) (N : Finset Query)
    (fixed : ∀ i, P i → s.cells i = N) (w : Words N) (d : Tape n) :
    (∑ b : s.Leaf n, if P b.1 ∧ s.assignment n b = ⟨N,(w,d)⟩ then s.wt n b else 0) =
      (∑ b : s.Leaf n, if P b.1 then s.wt n b else 0) / (2^256 : ℚ)^(N.card+n) := by
  rw [s.class_mass n P,Fintype.sum_sigma,sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : P i
  · have e := fixed i h
    subst N
    simp only [assignment,wt,h,true_and,if_true,Pair,pair_card,Nat.cast_pow,Nat.cast_ofNat]
    exact pick_pair _ _ _ _
  · simp [h]

#print axioms class_mass
#print axioms ff
end Space
#print axioms pair_card
#print axioms pick_pair
end
end Uniform2752.Reader.Prep.Measure
