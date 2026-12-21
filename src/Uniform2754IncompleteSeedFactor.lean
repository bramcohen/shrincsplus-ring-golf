import Uniform2754IncompleteSeedTransform
import Uniform2754IncompleteSeedRepair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def tailCost (i l : ℕ) := (finish flat ⟨i,l,0⟩ : ℚ)

theorem end_term (d i l b : ℕ) (hb : b ≤ l) :
    (l.choose b : ℚ) * polyPrice (l-b) d * guardSum i b =
      l.factorial * ((ways d (l-b) : ℚ) * tailCost i b) := by
  have eq : (l.choose b : ℚ) * b.factorial * (l-b).factorial = l.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  rw [←finish_eq,polyPrice,←waysEq8 _ _ _ le_rfl,Nat.cast_mul,←eq]
  unfold tailCost
  ring

theorem end_convolution (d i l : ℕ) :
    endSum d i l = l.factorial * ∑ j ∈ range (l+1), (ways d j : ℚ) * tailCost i (l-j) := by
  unfold endSum
  rw [mul_sum,←sum_range_reflect (fun j => (l.factorial : ℚ) *
    ((ways d j : ℚ) * tailCost i (l-j))) (l+1)]
  apply sum_congr rfl
  intro b hb
  have le : b ≤ l := by have := mem_range.mp hb; omega
  rw [end_term d i l b le,show l+1-1-b=l-b by omega,show l-(l-b)=b by omega]

#print axioms end_convolution
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
