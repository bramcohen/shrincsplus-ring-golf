import Uniform2754IncompleteForestGrid
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 250000
set_option Elab.async false

def weight (e j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 2^64 else (root 8 ((2^j-1)^e) 1).1

def weightOK (e j : ℕ) :=
  let a := (2^j-1)^e
  let p := root 8 a 1
  valid 8 a 1 && decide (p.1 * 2^64 = weight e j * p.2)

theorem allWeights : ∀ i < 9, weightOK 4 (i+1) = true ∧ weightOK 6 (i+1) = true ∧
    weightOK 7 (i+1) = true ∧ weightOK 8 (i+1) = true := by decide +kernel

theorem scaled_eq (p : Price) (i : ℕ) (pos : 0 < p.2) (eq : p.1 * 2^64 = i * p.2) :
    (amount p : ℚ) = (i : ℚ) / 2^64 := by
  simp only [amount,NNRat.cast_div,NNRat.cast_natCast]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast eq

theorem weight_eq {e j : ℕ} (he : e = 4 ∨ e = 6 ∨ e = 7 ∨ e = 8) (hj : j < 10) :
    (forestPrice 8 e j : ℚ) = (weight e j : ℚ) / 2^64 := by
  cases j with
  | zero =>
    have base : labelBase 0 = 0 := by
      apply NNRat.coe_injective
      change (2:ℚ)^0-1 = 0
      norm_num
    have ub := RootGrid.upper (Terminal.tier 8 0) (Terminal.tierPos 8 0)
      (i:=0) (x:=0) (n:=8) (by decide) (by simp)
    rw [Nat.cast_zero,zero_div] at ub
    have z : Terminal.grid.up 8 0 = 0 := le_antisymm ub (by positivity)
    rw [forestPrice,base,zero_pow (by omega : e ≠ 0),z]
    simp [weight]
  | succ j =>
    obtain ⟨a,b,c,d⟩ := allWeights j (by omega)
    have ok : weightOK e (j+1) = true := by
      rcases he with rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
      · exact d
    simp only [weightOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [forest_eq (by decide : 0 < 8) ok.1]
    exact scaled_eq _ _ (root_pos _ _ _) ok.2

#print axioms weight_eq
end
end Uniform2754.GridCalc
