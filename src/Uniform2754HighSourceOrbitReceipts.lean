import Uniform2754HighSourceOrbitDemand
import Uniform2754HighSourceOrbitOwners
import Uniform2754HighSourceRule
import Alias29ContactsPairAverage
import Uniform2754HighSourceHand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {f : FrameOf} {k : Fin 3} {t n : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
 (C : Programs f k t u)
abbrev Demands (n : ℕ) := ∀ a d s e, Claim (C a d s e) n
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
