import Uniform2754SmallDueWindow
import Alias29ContactsPairUnit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {b : ℕ}
 {g : H → Status} {w : Window}
namespace Duty
structure Snapshot (b : ℕ) (g : H → Status) (w : Window) where
 X : Finset H
 Y : Finset H
 Z : Finset H
 h : FullFits b g w
 cx : X.card=w.x
 cy : Y.card=w.y
 cz : Z.card=w.z
 mx : marked b g 1 ⊆ X
 my : marked b g 2 ⊆ Y
 mz : marked b g 3 ⊆ Z
 ax : X ⊆ atAge b g 1
 ay : Y ⊆ atAge b g 2
 az : Z ⊆ univ \ (atAge b g 0 ∪ X ∪ Y)
 allZ : atAge b g 3 ⊆ Z
structure Palette (b : ℕ) (g : H → Status) (w : Window) extends Snapshot b g w where
 yellow : Paint b g 2 w.ty Y
 blue : Paint b g 3 w.tz Z
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
