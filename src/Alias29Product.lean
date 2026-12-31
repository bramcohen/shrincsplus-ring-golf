import Alias29Grid
import RootFitsPayload
namespace Short2755.Primary.RootGame.Alias29.Load
open Windows Distinct Census Finset RateAudit _root_.Alias29 Moment
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable {B X I K D : Type} [Fintype B] [Fintype X] [DecidableEq X] [Fintype I] [Fintype K]
 [Fintype D] [Nonempty D]
structure LocalLaw (d : Grid B) (D : Type) [Fintype D] [Nonempty D] where
 score : Fin 3 → ℕ → D → ℚ
 matchesTest : ∀ g : ℚ → ℚ, g 0 = 0 → (∀ v, 0 ≤ v → 0 ≤ g v) →
  ∀ t j, umean D (fun z => g (score t j z)) = d.test g t j
namespace LocalLaw
variable {d : Grid B} (a : LocalLaw d D)
variable (w : Row) (ν : Law K) (m : K → Mask X) (μ : Law I) (x : S0 X → I → ℚ)
end LocalLaw
end
end Short2755.Primary.RootGame.Alias29.Load
