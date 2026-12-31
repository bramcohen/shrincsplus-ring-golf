import Uniform2754HighSourceJointPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
abbrev Stop := Option (ℕ × Site)
def suitable (lag i j l u : ℕ) : Stop → Prop
 | none => i+j+l≤u
 | some (d,r) => u < i+j+l ∧ (if u < i then lag+4 else if u < i+j then lag+8 else lag+12) ≤ d ∧
    Role P d r
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
