import Alias29PartialRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paths Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u : ℕ}
 {key : X → Fin u} {w : Path}
abbrev Amount (H : Type) := (H → Status) → (H → Choice) → ℚ
def afterCost (b : Fin 11) (m : Mask) (V : Amount H) (g : H → Status)
    (r : H → Choice) (z : H → Fin (radix b.val)) :=
 avg (fun t => Masks.ind (matchesMask b.val m r z t)) * V g r
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
