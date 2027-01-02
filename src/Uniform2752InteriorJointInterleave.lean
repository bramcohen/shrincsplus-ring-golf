import Uniform2752InteriorJointDatedOrders

/-! JointInterleave2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K L P : Type} [Fintype K] [Fintype L] [Fintype P]

def strings (K : Type) [Fintype K] (g : L → Fin 4) : ℚ :=
  ∑ d : K → Fin 4, if correct d g then 1 else 0

theorem interleaveSum (g : L → Fin 4)
    (b : ∀ d : K → Fin 4, correct d g → (P ≃ MatchesBy d g))
    (F : (K ≃ L) → ℚ) (H : P → ℚ)
    (read : ∀ d h p, F (assembleBy (b d h p)) = H p) :
    ∑ e, F e = strings K g * ∑ p, H p := by
  rw [orderSum g,strings,sum_mul]
  apply sum_congr rfl
  intro d _
  by_cases h : correct d g
  · rw [if_pos h,one_mul]
    exact (Fintype.sum_equiv (b d h) H (fun v => F (assembleBy v))
      (fun p => (read d h p).symm)).symm
  rw [if_neg h,zero_mul]
  exact sum_eq_zero fun v _ => (h fun i => Fintype.card_congr (v i)).elim

theorem interleaveAvg (e₀ : K ≃ L) (g : L → Fin 4)
    (b : ∀ d : K → Fin 4, correct d g → (P ≃ MatchesBy d g))
    (F : (K ≃ L) → ℚ) (H : P → ℚ)
    (read : ∀ d h p, F (assembleBy (b d h p)) = H p) :
    (∑ e, F e) / ((Fintype.card K).factorial : ℚ) =
      (∑ p, H p) / (Fintype.card P : ℚ) := by
  have count := interleaveSum g b (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_equiv e₀] at count
  have pos : ((Fintype.card K).factorial : ℚ) ≠ 0 := by positivity
  have nz : (Fintype.card P : ℚ) ≠ 0 := by
    intro z
    exact pos (count.trans (by rw [z,mul_zero]))
  rw [interleaveSum g b F H read,div_eq_div_iff pos nz,count]
  ring

#print axioms interleaveSum
#print axioms interleaveAvg
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival.DatedOrders
