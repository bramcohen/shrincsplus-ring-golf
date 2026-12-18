import Alias29FineLimit
import Alias29FlatEdge
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29 _root_.Alias29.Radix
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 70000
theorem nextUniform {u q b : ℕ} (h : VerifiedSize u q) (hb : b<11) :
    Integer.singleSafe q (Integer.memo (Integer.uniform u q (10-b))) := by
  intro i hi
  rw [Integer.memoEq]
  by_cases t : b=10
  · subst b;exact Integer.baseSafe u q i hi
  rw [show 10-b=11-(b+1) by omega]
  exact (h (b+1) (by omega) (by omega)).2 i hi
theorem scalarSafe {b s k a c i : ℕ} (hs : Integer.legalSlot (Integer.shape b) s)
    (hb : Integer.blocked s a c=false) (ht : k+a+c≤28) (hi : i≤k+a+c) :
    Integer.scalar (Integer.shape b) s k a c i ≤ 2^196 := by
  have hl := hs
  unfold Integer.legalSlot at hl
  by_cases h : k+a+c≥7
  · have h4 : s≤4 := by omega
    rw [Integer.scalar,if_pos h,←smallFull _ _ _ _ h4,Nat.shiftRight_eq_div_pow,pow_mul,
      ←Radix.field,bareRead _ _ _ _ h4 ht _ (by decide) i (by omega)]
    exact (le_trans (sum_le_sum_of_subset (filter_subset _ _)) (bareBound _ _ _ _ h4 ht)).trans
      (by decide +kernel)
  have m := Integer.checkedMass _ (by omega) _ (by omega) hs k (by omega) a (by omega) c
    (by omega) (by omega) hb
  exact (m.2 i hi).trans ((Nat.mul_le_mul_left _ m.1).trans (by decide +kernel))
theorem tailSafe {b s k a c q : ℕ} {U : ℕ → ℕ} (hs : Integer.legalSlot (Integer.shape b) s)
    (hb : Integer.blocked s a c=false) (ht : k+a+c≤q) (hq : q≤28) (hu : Integer.singleSafe q U) :
    Integer.plainTail (Integer.shape b) s k a c U ≤ 2^441 := by
  unfold Integer.plainTail
  refine (Integer.ceilLe _ _ (divisorPos ..)).trans ?_
  rw [Integer.summed]
  have h (i : ℕ) (hi : i ∈ range (k+a+c+1)) :
      Integer.scalar (Integer.shape b) s k a c i * U i ≤ 2^196*2^240 := by
    have := mem_range.mp hi
    exact Nat.mul_le_mul (scalarSafe hs hb (ht.trans hq) (by omega)) (hu i (by omega)).le
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (show k+a+c+1 ≤ 29 by omega)).trans (by decide +kernel)
#print axioms tailSafe
end Short2755.Primary.RootGame.Alias29.Reentry
