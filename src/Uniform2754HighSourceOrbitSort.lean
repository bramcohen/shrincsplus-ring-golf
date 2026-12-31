import Uniform2754HighSourceOrbitPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
abbrev Bands := Fin 3 → Fin 4
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} (P : Prefix s f k t)
def scheduled (lag : ℕ) (b : Fin 4) : Stop → Prop
 | none => b.val=3
 | some (d,r) => b.val < 3 ∧ lag+4*(b.val+1) ≤ d ∧ Role P d r
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
