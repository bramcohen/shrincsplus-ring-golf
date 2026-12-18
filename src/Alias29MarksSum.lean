import Alias29FlatBill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000
set_option exponentiation.threshold 4000
def markEntry (b s d k a c i : ℕ) :=
  unpack Paths.base (FastRows.markValue b s d k a c FastRows.base).toNat i
theorem excessRead (b s k a c i : ℕ) (hs : s≤4) (ht : k+a+c ≤ 6)
    (hi : i≤k+a+c) (hn : 0 < i) :
    Integer.excess (Integer.shape b) s k a c i =
      2048 * ∑ d ∈ Icc 1 3, markEntry b s d k a c i := by
  rw [Integer.excess]
  split
  · rename_i h
    have ha : a=0 := by omega
    have hc : c=0 := by omega
    subst a;subst c
    have e : ∑ d ∈ Icc 1 3, markEntry b s d k 0 0 i = 0 := by
      apply sum_eq_zero
      intro d hd
      rw [markEntry,←markCorrect _ _ _ _ _ _ hs ⟨(mem_Icc.mp hd).1,le_trans (mem_Icc.mp hd).2 (by decide)⟩]
      exact clearInternal b s d k hs (mem_Icc.mp hd) (by omega) i hn (by omega)
    rw [e,mul_zero]
  rw [markRead _ _ 1 _ _ _ _ hs (by constructor <;> decide),
      markRead _ _ 2 _ _ _ _ hs (by constructor <;> decide),
      markRead _ _ 3 _ _ _ _ hs (by constructor <;> decide),
      show Icc (1:ℕ) 3 = {1,2,3} by decide]
  simp [markEntry,add_assoc]
theorem marksSum (b s q k a c : ℕ) (z : Count) (F : Next) (hs : s ≤ 4) (ht : k+a+c ≤ 6) :
    Frame.markCost b s k a c (plainUnit b q (k+a+c) z F) =
    ∑ i ∈ range (k+a+c+1), (Integer.excess (Integer.shape b) s k a c i:ℚ) *
      F (z.next q (k+a+c) i 0) 0 / ((radix b:ℚ)*2048) := by
  unfold Frame.markCost Frame.columnSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [←sum_mul,←Nat.cast_sum,plainUnit,markUnit]
  by_cases h : i=0
  · subst i; simp [Count.next,Integer.excess]
  rw [if_neg (show (z.next q (k+a+c) i 0).k ≠ 0 from h),
      excessRead _ _ _ _ _ _ hs ht (by have := mem_range.mp hi;omega) (by omega)]
  unfold markEntry
  push_cast
  ring
#print axioms marksSum
end
end Short2755.Primary.RootGame.Alias29.Reentry
