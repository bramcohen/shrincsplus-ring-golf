import Uniform2752InteriorBandDiscount
import Uniform2752InteriorBandMatrix
import Uniform2752InteriorBandRoundPrice

/-! JointSlotDiscount2752. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset Uniform2752InteriorBandMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem exclusionRatio (M u n : ℕ) (hm : 0 < M) (hu : 0 < u) :
    RootDeduct.pos ((M : ℚ)/u - n) / ((M : ℚ)/u) = ((M-u*n : ℕ) : ℚ)/M := by
  have up : (0 : ℚ) < u := by exact_mod_cast hu
  have mp : (0 : ℚ) < M := by exact_mod_cast hm
  unfold RootDeduct.pos
  by_cases le : u*n ≤ M
  · have h : (n : ℚ) ≤ (M : ℚ)/u := by
      rw [le_div_iff₀ up,mul_comm]
      exact_mod_cast le
    rw [max_eq_left (sub_nonneg.mpr h),Nat.cast_sub le,Nat.cast_mul]
    field_simp <;> ring
  · have weak : M ≤ u*n := by omega
    have h : (M : ℚ)/u ≤ n := by
      rw [div_le_iff₀ up,mul_comm]
      exact_mod_cast weak
    rw [max_eq_right (sub_nonpos.mpr h),Nat.sub_eq_zero_of_le (weak)]
    simp

theorem excludingPays (S : Slot) (u C n : ℕ) (H : ℚ) (hu : 0 < u) (hc : 0 < C)
    (fee : H ≤ (S.fee : ℚ)/C) :
    let cap := (S.maximum : ℚ)/u
    (if cap = 0 then 0 else H * (RootDeduct.pos (cap-n)/cap)) ≤
      (S.excluding u n : ℚ)/C := by
  dsimp only
  by_cases zero : S.maximum = 0
  · simp [Slot.excluding,zero]
  have hm := Nat.pos_of_ne_zero zero
  have nz : (S.maximum : ℚ)/u ≠ 0 := by positivity
  rw [if_neg nz,exclusionRatio _ _ _ hm hu,Slot.excluding,if_neg zero]
  refine (mul_le_mul_of_nonneg_right fee (by positivity)).trans ?_
  have h := Sieve.Later.Fees.round_up (S.fee*(S.maximum-u*n)) S.maximum hm
  rw [Nat.cast_mul] at h
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (by positivity : (0 : ℚ) ≤ C))
  ring

variable {ι ρ : Type} [Fintype ι] [LinearOrder ρ] {M : Model ι ρ}
    {H H' : ρ → ℚ} {P Q : ι → ℚ}

theorem discountSlot (t : ρ) (S : Slot) (u C n : ℕ) (hu : 0 < u) (hc : 0 < C)
    (fee : H t ≤ (S.fee : ℚ)/C)
    (cap : ∀ m ∈ M.Mon t, ∀ y ∈ m, P y ≤ (S.maximum : ℚ)/u)
    (one : ∀ m ∈ M.Mon t, M.κ t m ≠ 0 → ∃ y ∈ m, Q y ≤ max (P y - n) 0)
    (price : (S.excluding u n : ℚ)/C ≤ H' t) : M.Discount H H' P Q t :=
  Or.inr ⟨(S.maximum : ℚ)/u,n,by positivity,by positivity,cap,one,
    (excludingPays S u C n (H t) hu hc fee).trans price⟩

#print axioms exclusionRatio
#print axioms excludingPays
#print axioms discountSlot
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
