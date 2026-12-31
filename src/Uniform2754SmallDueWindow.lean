import Alias29ContactsPairForward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 11500
variable {H : Type} [Fintype H] [DecidableEq H]
 {b u : ℕ} {g : H → Status} {w : Window}
namespace Duty
def fullWithin (a t : ℕ) := t≤2 ∧ (a=0 → t=0)
structure FullFits (b : ℕ) (g : H → Status) (w : Window) : Prop where
 reach : Restrict b g
 k : (atAge b g 0).card = w.k
 x : (atAge b g 1).card = w.x
 y : (atAge b g 2).card = w.y
 z : (atAge b g 3).card ≤ w.z
 tx : coveredBy b g 1 w.tx
 ty : coveredBy b g 2 w.ty
 tz : coveredBy b g 3 w.tz
 capX : fullWithin w.x w.tx
 capY : fullWithin w.y w.ty
 capZ : fullWithin w.z w.tz
 size : w.k + w.x + w.y + w.z ≤ Fintype.card H
end Duty
open Duty
namespace Flow
variable {r : H → Choice} {m : Mask} (f : Flow b u g r)
include f
end Flow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
