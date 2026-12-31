import Uniform2754HighSourceOrbitPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {f : FrameOf} {k : Fin 3} {t : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
 (C : Programs f k t u)
def dated (a d : ℕ) := ((u.total-a).descFactorial d : ℚ) / 2048^d
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
