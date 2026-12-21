import Uniform2754IncompleteWaveSeed
import Alias29PinAllWays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def guardSum (i m : ℕ) : ℚ :=
  ∑ a ∈ range (i+1), if a+m ≤ 4 then (i.choose a : ℚ) * Reentry.Partial.merged a m else 0

theorem merged_eq (a m : ℕ) (h : a+m ≤ 4) :
    (_root_.Uniform2754.IncompleteRows.fee a m : ℚ) * m.factorial =
    Reentry.Partial.merged a m := by
  have same : ∀ x < 5, ∀ y < 5,
      _root_.Uniform2754.IncompleteSeedForm.invoice x y = Reentry.Partial.invoice x y := by
    decide +kernel
  simp only [_root_.Uniform2754.IncompleteRows.fee,Reentry.Partial.merged,
    same a (by omega) m (by omega),NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_mul,
    NNRat.cast_pow,NNRat.cast_ofNat]
  have pos : (0:ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  field_simp

theorem finish_eq (i m : ℕ) :
    (finish flat ⟨i,m,0⟩ : ℚ) * m.factorial = guardSum i m := by
  by_cases hm : m ≤ 4
  · have eq : (range (i+1)).filter (fun a => a+m ≤ 4) = range (min i (4-m)+1) := by
      ext a
      simp only [mem_filter,mem_range]
      omega
    unfold guardSum
    rw [←sum_filter,eq]
    simp only [finish,guardSeed,hm,if_true,lin,Nat.choose_zero_right,flat,one_pow,
      Nat.cast_one,mul_one,billOf,NNRat.cast_sum,NNRat.cast_mul,NNRat.cast_natCast,sum_mul]
    apply sum_congr rfl
    intro a ha
    rw [mul_assoc,merged_eq a m (by have := mem_range.mp ha; omega)]
  have no (a : ℕ) : ¬a+m ≤ 4 := by omega
  simp [finish,guardSeed,hm,guardSum,no]

#print axioms finish_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
