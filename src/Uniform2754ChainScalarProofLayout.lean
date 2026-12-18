import Uniform2754ChainScalarProofEnd
import Alias29PinAllWays
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29 _root_.Alias29.CDF
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

theorem triangular (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ h ∈ range n, ∑ i ∈ range (h+1), f i (h-i)) =
    ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ]
    simp only [Nat.sub_self,show n+1-n=1 by omega,sum_range_one]
    rw [←add_assoc,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,sum_range_succ]

theorem layoutCost : rs (fun i => (FastEnd.layouts i:ℚ)*x^i) 78 ≤ 1/25 := by
  decide +kernel

theorem layoutWays (d n : ℕ) (hn : n ≤ 78) :
    (∑ i ∈ range n, (FastEnd.ways d i : ℚ) * x^i) ≤ (1/25:ℚ)^d := by
  have hx := xp
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => simp [FastEnd.ways]
  | succ d ih =>
    have e (m : ℕ) :
        (FastEnd.ways (d+1) m : ℚ)*x^m =
        ∑ i ∈ range (m+1), ((FastEnd.ways d i : ℚ)*x^i) *
          ((FastEnd.layouts (m-i):ℚ)*x^(m-i)) := by
      rw [FastEnd.ways,Short2755.Primary.RootGame.Alias29.Paths.accFast,acc_eq,Nat.cast_sum,sum_mul]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [Nat.cast_mul,show x^m = x^i*x^(m-i) by rw [←pow_add, Nat.add_sub_of_le (by omega)]]
      ring
    simp_rw [e]
    rw [triangular n (fun i j => ((FastEnd.ways d i : ℚ)*x^i) * ((FastEnd.layouts j:ℚ)*x^j)),pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih n hn) (by norm_num : (0:ℚ) ≤ 1/25))
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b := layoutCost
    rw [rs_eq] at b
    exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => by positivity)) b
#print axioms layoutWays
end
end Uniform2754.ChainScalarProof
