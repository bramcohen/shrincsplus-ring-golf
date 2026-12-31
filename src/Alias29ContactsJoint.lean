import Alias29ContactsLaw
import Alias29ContactsFill
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
variable {X H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
 {p : X → Path} {key : X → Fin u} {w : Path}
 {S : H → Finset X} {M : H → ℚ} {g : H → Stage}
abbrev Choices (g : H → Stage) (u b : ℕ) := (j : H) → Fin (menu (g j) u b).length
def picked (i : Choices g u b) (j : H) := (menu (g j) u b).get (i j)
omit [Fintype H] [DecidableEq H] in
def centers (g : H → Stage) := univ.filter (fun j => (g j).live=true)
omit [DecidableEq H] in
end
end Short2755.Primary.RootGame.Alias29.Reentry
