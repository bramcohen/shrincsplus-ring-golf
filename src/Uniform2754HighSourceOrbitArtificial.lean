import Uniform2754HighSourceOrbitFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false
structure Seeded (p : Ticket → Path) (w : Path) (t : ℕ) : Prop where
 early : t ≤ 8
 initial : ∀ x,(p x).site t=w.site t
 later : ∀ x j,t ≤ j → j<46 → (p x).dir j=Event.turn x j
variable {p : Ticket → Path} {w : Path} {t : ℕ} (h : Seeded p w t)
def centered (p : Ticket → Path) (w : Path) (x : Ticket) := (p x).site 8=w.site 8
include h in
include h in
include h in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
