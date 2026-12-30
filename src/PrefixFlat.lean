import BuildTrial
import Extensions
import PrefixCap
namespace Short2755.Primary.RootGame.CellChoice.Prefix
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open Alt131.Bucket
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
theorem flat (x : ℚ) :
    uniform 0 (fun _ _ => x) = x ∧ rectangle (fun _ _ => x) = x := by
  constructor
  · rw [uniform,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
    decide +kernel
  · simp only [rectangle,sum_const,card_univ,Fintype.card_fin,card_range,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    rw [←mul_assoc,mul_comm ((Q:ℚ)+1),mul_div_cancel_left₀]
    positivity

theorem separate (q : ℕ) (x y : ℚ) (_lo : 0 ≤ x) (le : x ≤ y)
    (fy : floorQ ≤ y) (hi : y ≤ 1) :
    1-(1-x)^q ≤ floorQ*q+(1-(1-(y-floorQ))^q) := by
  have fp : 0 ≤ floorQ := by decide +kernel
  have a := pow_le_pow_left₀ (sub_nonneg.mpr hi) (sub_le_sub_left le 1) q
  suffices h : (1-(y-floorQ))^q ≤ floorQ*q+(1-y)^q by linarith
  clear a
  induction q with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have c := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-(y-floorQ) by linarith)
    have d := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n:=n) (sub_nonneg.mpr hi) (by linarith : 1-y ≤ 1)) fp
    have e := mul_le_mul_of_nonneg_left fy
      (show 0 ≤ floorQ*n by positivity)
    linarith only [c,d,e]

variable {I : Type} [Fintype I] {q : ℕ} (a : Trial I q)
theorem covered (w : Row) (i : I) (x : ℚ) (lo : 0 ≤ x) (le : x ≤ a.tape.mx i)
    (weak : a.weak i = 0) (dead : a.dead i = 0)
    (pos : 0 ≤ terminalCost a.count.n w a.earlyScore i) :
    1-(1-x)^q + terminalCost a.count.n w a.earlyScore i ≤ upper a w (fun _ => 0) i := by
  have h := separate q x _ lo le (a.tape.low i) (a.tape.hi i)
  have h0 : 0 ≤ 1-(1-x)^q := sub_nonneg.mpr
    (pow_le_one₀ (by linarith [a.tape.hi i]) (by linarith))
  have t := mul_le_mul_of_nonneg_right (by decide +kernel : (1:ℚ) ≤ tier) pos
  have b : 1 ≤ biasFactor := by decide +kernel
  have extra := le_mul_of_one_le_left (add_nonneg h0 pos) b
  apply extra.trans
  apply le_add_of_le_of_nonneg _ (by decide +kernel)
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans b)
  unfold main
  rw [weak,dead]
  linarith only [h,t]
#print axioms flat
#print axioms covered
end
end Short2755.Primary.RootGame.CellChoice.Prefix
