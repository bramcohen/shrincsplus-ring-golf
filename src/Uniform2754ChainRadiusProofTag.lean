import Uniform2754SmallDuePalette
import Uniform2754SmallDueShare
import Alias29ContactsPairBlend
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ}
 {g : H → Status} {w : Window} {r : H → Choice} {m : Mask}
def eraseThree (t : ℕ) := if t=3 then 2 else t
def erased (w : Window) : Window :=
 { w with tx := eraseThree w.tx, ty := eraseThree w.ty, tz := eraseThree w.tz }
omit [Fintype H] [DecidableEq H] in
def Safe (b : ℕ) (g : H → Status) (a t : ℕ) :=
 t = 3 → ∀ j, ageAt b (g j) = a → badge (g j) ≠ 2
structure Tagged (b : ℕ) (g : H → Status) (w : Window) : Prop where
 fit : LegalFits b g (erased w)
 x : Safe b g 1 w.tx
 y : Safe b g 2 w.ty
 z : Safe b g 3 w.tz
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty
