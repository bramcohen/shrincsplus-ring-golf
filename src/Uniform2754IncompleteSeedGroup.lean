import Uniform2754IncompleteSeedCommute
import Uniform2754IncompleteSeedMaskSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)


theorem groupWords (k h : ℕ) (cap : k+h ≤ 28) :
    (unpaidWords flat k h : ℚ) =
      ∑ n ∈ range (h+1), ∑ i ∈ range (n+k+1),
      ∑ a ∈ range (h-n+1), ∑ b ∈ range (a+i+1), terminalPair k n i a b (h-n-a) := by
  rw [unpaid_eq k h cap,roll]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro i _
  simp only [commute,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp only [terminalPair,mul_sum]

#print axioms groupWords
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
