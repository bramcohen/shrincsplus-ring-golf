import Uniform2754IncompleteD1MaskStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem maskDot (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (source : State)
    (a n : ℕ) (ms : ℕ → Marks) (mass : ℕ → ℕ) (shape : ∀ l < n, (ms l).active.length = a) :
    let s := source.reset r t
    (∑ l ∈ range n, (mass l : ℚ) * step p r t f (masked source (ms l))) =
      ∑ h ∈ range (a+1), binomial (s.center-a)
        (fun j => ∑ l ∈ range n, (mass l : ℚ) * maskModes p r t f s (ms l) h j) := by
  let s := source.reset r t
  have eq (l : ℕ) (hl : l ∈ range n) :
      (mass l : ℚ) * step p r t f (masked source (ms l)) =
        ∑ h ∈ range (a+1), (mass l : ℚ) *
          binomial (s.center-a) (maskModes p r t f s (ms l) h) := by
    rw [maskStep,shape l (mem_range.mp hl),mul_sum]
  rw [sum_congr rfl eq,sum_comm]
  apply sum_congr rfl
  intro h _
  simp only [binomial,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  exact mul_left_comm _ _ _

#print axioms maskDot
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
