import Uniform2754IncompleteSeedRoll
import Uniform2754IncompleteSeedJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

def required (v : Masks.Mask) (k n i : ℕ) :=
  ∑ m ∈ range 16, if selects m v then table k n m i else 0

def terminalPair (k n i a b h : ℕ) :=
  ∑ m ∈ range 16, table k n m i * ∑ l ∈ range 16,
    table i a l b * conv (failedSlots m).length (conv (failedSlots l).length (tailCost b)) h

theorem maskPair (k n i a b h : ℕ) :
    (h.factorial : ℚ) * terminalPair k n i a b h =
      ∑ v : Masks.Mask × Masks.Mask, required v.1 k n i *
        (required v.2 i a b * terminalPrice8 (degree4 v.1+degree4 v.2) b h) := by
  unfold terminalPair required
  simp only [sum_mul]
  simp only [mul_sum]
  conv_rhs =>
    rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [mul_left_comm,mul_left_comm (h.factorial : ℚ),joined_transform (mem_range.mp hm)
    (mem_range.mp hl),mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  by_cases x : selects m v.1 <;> by_cases y : selects l v.2 <;> simp [x,y]

#print axioms maskPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
