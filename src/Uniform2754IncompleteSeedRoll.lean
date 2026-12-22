import Uniform2754IncompleteSeedWays
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

def table (k n m i : ℕ) : ℚ := tableOf spec32 flat 0 false k n m i 0

theorem flat_table (k n m i b : ℕ) :
    (tableOf spec32 flat b false k n m i 0 : ℚ) = table k n m i := by
  rfl

def roll (F : ℕ → ℕ → ℚ) (k h : ℕ) :=
  ∑ n ∈ range (h+1), ∑ i ∈ range (n+k+1), ∑ m ∈ range 16,
    table k n m i * conv (failedSlots m).length (F i) (h-n)

theorem roll_eq (F : _root_.Uniform2754.IncompleteEndFold.End → ℚ≥0) (b k h : ℕ) (g : Bool) (cap : k+h ≤ 28) :
    (wordKernel (block repairPrice flat b g false) F ⟨k,h,0⟩ : ℚ) =
      roll (fun i j => (F ⟨i,j,0⟩ : ℚ)) k h := by
  unfold wordKernel block roll
  simp only [Nat.zero_add,range_one,sum_singleton,Nat.sub_zero,NNRat.cast_sum,
    apply_ite ((↑) : ℚ≥0 → ℚ),NNRat.cast_mul,NNRat.cast_zero,flat_table]
  rw [sum_comm]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (show h+1 ≤ 28-k+1 by omega)) ?_)
  · apply sum_congr rfl
    intro n hn
    have hn' := mem_range.mp hn
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro i hi
    unfold conv
    rw [mul_sum]
    refine Eq.trans ?_ (sum_subset (range_mono (show h-n+1 ≤ h+1 by omega)) ?_)
    · apply sum_congr rfl
      intro j hj
      have le := mem_range.mp hj
      have aux : g = true → h-n-j+k+n ≤ 28 := by omega
      rw [if_pos ⟨by omega,by omega,by omega,aux⟩]
      rw [repair_eq b m j (by omega),NNRat.cast_natCast,mul_assoc]
    · intro j _ out
      simp only [mem_range] at out
      simp [show ¬n+j ≤ h by omega]
  · intro n hn out
    simp only [mem_range] at out
    apply sum_eq_zero
    intro m _
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp [show ¬n+j ≤ h by omega]

#print axioms roll_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
