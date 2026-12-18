import Alias29ContactsPairGather
import Alias29ContactsPairRankLiteEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 10800

theorem seriesEq (x L : ℕ) : PairLite.series x L = ∑ k ∈ range (L+1), x^k := by
  induction L with
  | zero => simp [PairLite.series]
  | succ j ih =>
    rw [sum_range_succ',PairLite.series,ih,mul_sum]
    simp only [pow_succ',pow_zero]
    rw [add_comm]

variable (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (t : Quad) (R T L : ℕ) (m d : Mask)
theorem powerCenter :
    codeTerm u b k n m v t R =
      codeTerm u b 0 n m v t R *
        (booth u b (fun _ => false) .centered none v t R none)^k := by
  simp only [codeTerm,pow_zero]
  ring

theorem seriesRank (h : ∀ j,t j≤cap b+1) :
    (∑ k ∈ range (L+1), codeTerm u b k n m v t R * T^k) =
      PairLite.calcTerm u b 0 n v R (masksEquiv m) (t 0) (t 1) (t 2) (t 3) *
      PairLite.series (T*PairLite.center b R (t 0) (t 1) (t 2) (t 3)) L := by
  have z : PairLite.center = center := by
    funext a c x y w s
    simp only [PairLite.center,center,cntFast];rfl
  rw [termLite,←calcTermEq,←manualEq u b 0 n v t R m h,seriesEq,z,←centerEq,
    ←centerDigitsEq b t R u v h,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [powerCenter u b j,mul_pow]
  ring

theorem sumPower :
    (∑ k ∈ range (L+1), integralCode u b k n m v d R * (T:ℤ)^k) =
      PairLite.summed u b n v R T L (masksEquiv m) (masksEquiv d) := by
  simp only [integralCode,sum_mul]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext y
    rw [sum_comm]
  simp only [PairLite.summed,totalLite]
  apply projectBounded b (fun t x => ∑ k ∈ range (L+1),
    orientInt d x * (codeTerm u b k n m v t R:ℤ) * (T:ℤ)^k)
  intro a h
  have z : orientInt d (markSlot b a) =
      PairLite.calcOrient b (masksEquiv d) (a 0) (a 1) (a 2) (a 3) := by
    rw [signProductEq];rfl
  simp only [mul_assoc,←mul_sum,z,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_sum,
    seriesRank u b n v a R T L m h]
  split
  · rename_i e;rw [e,zero_mul]
  rfl
#print axioms sumPower
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
