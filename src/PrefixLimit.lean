import PrefixEight
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}
def fee (w : Row) := if w.cap = 1024 then firstFee else early131 (Gain.tune w)
theorem numeric (w : Row) (hw : w ∈ tightTable) :
  w.cap ≤ 71761947897 ∧ 0 ≤ fee w ∧
  1/2^367 + 2*(w.cap:ℚ)*(1/2/scale) ≤ (max w.lo (2^48):ℕ)*fee w ∧
  (w ≠ tightG → 2^48 ≤ w.lo ∧ fee w = early131 (Gain.tune w)) := by
 simp [tightTable] at hw
 rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
 · intro h; exact (h rfl).elim
 all_goals intro _; decide +kernel
end
end Short2755.Primary.RootGame.PrefixMean
