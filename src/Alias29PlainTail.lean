import Alias29InitialScore
import Alias29PlainUpper
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
theorem dyadMul (x y : ℕ) : dyad (x*y) = (x:ℚ) * dyad y := by
  rw [dyad,dyad,Nat.cast_mul,mul_div_assoc]
theorem dyadSum (n : ℕ) (f : ℕ → ℕ) :
    dyad (Integer.summ f n) = ∑ i ∈ range n, dyad (f i) := by
  rw [Integer.summed,dyad,Nat.cast_sum,sum_div];rfl
theorem dyadCeil (x y : ℕ) (hy : y>0) :
    dyad x / y ≤ dyad (Integer.ceil x y) := by
  rw [dyad,dyad,div_right_comm]
  exact div_le_div_of_nonneg_right (ceilUpper _ _ hy) (by positivity)
theorem plainPrice (u b s q r k a c : ℕ) (z : Count) (tag : ℕ → ℕ → Bool)
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (ht : k+a+c ≤ 28) (hq : k+a+c ≤ q) (hn : ∀ i, tag (k+a+c) i=false) :
    blockFee b s q r k a c z tag (price u q (b+1)) / (16*(radix b:ℚ))^(k+a+c) ≤
      (2:ℚ)^forwardPower z q (k+a+c) * dyad (Integer.plainTail (Integer.shape b) s k a c
        (Integer.memo (Integer.uniform u q (10-b)))) := by
  refine (rawBound u b s q r k a c z tag hs hb ht hq hn).trans ?_
  rw [Integer.plainTail]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (dyadCeil _ _ (divisorPos _ _ _ _)) (by positivity))
  rw [dyadSum,←mul_div_assoc,mul_sum,divCost]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [dyadMul,Integer.memoEq,fallback,mul_left_comm]
#print axioms plainPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry
