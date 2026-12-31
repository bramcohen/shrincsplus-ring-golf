import Alias29ColumnStopped
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Finset Counter92
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {S : Type} [Fintype S] (μ : Law S) (x : ℚ)
structure Frame (S : Type) where
 alarm : S → ℚ
 surv : S → ℚ
 interval : ∀ i, 0 ≤ surv i ∧ surv i ≤ 1
variable {μ x} {p r : Frame S}
variable {q : ℕ}
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
