import Uniform2754ImagesDirectPath
import Uniform2754ImagesSaved
import Uniform2754ImagesLive
import Uniform2754ImagesReceipt
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 6200
set_option exponentiation.threshold 600
variable (h : Packet → Ans) (w : Width) (p : Position) (o : Fin 64) (x : Base × Base)
  (k : Fin (rootCount w)) (b c : Bool) (d e : Fin 8)

theorem matchRecord (u : valid (menu h w p (sub o 0) x.1))
    (v : valid (menu h w p (sub o 1) x.2)) :
    record h w p o x k b c d e = chosen h p o w x.1 x.2 k b c d e := by
  have l := quarterSaved h w p (sub o 0) x.1 (rootTickets w k).1 u c d
  have r := quarterSaved h w p (sub o 1) x.2 (rootTickets w k).2 v c d
  have y := halfSaved h w p (sub o 0) x.1 (rootTickets w k).1 u e
  have z := halfSaved h w p (sub o 1) x.2 (rootTickets w k).2 v e
  cases b
  · exact congrArg₂ (fun a b => Saved.mk (pick c (tickets w (rootTickets w k).1)) a b) l z
  · exact congrArg₂ (fun a b => Saved.mk (pick c (tickets w (rootTickets w k).2)) a b) r y

theorem agreedRoot (u : valid (menu h w p (sub o 0) x.1))
    (v : valid (menu h w p (sub o 1) x.2)) :
    actualRoot h w p o x k =
      finish h p o (route (small w) ((menu h w p (sub o 0) x.1).2 0) (rootTickets w k).1)
        (route (small w) ((menu h w p (sub o 1) x.2).2 0) (rootTickets w k).2) := by
  rw [←verifyAny h w p o x k false false 0 0,matchRecord _ _ _ _ _ _ _ _ _ _ u v]
  exact restoreOwner h w p o x.1 x.2 k false false 0 0 u v

theorem matchesEntry (pos : Place) (xs : Bases) (g : Draw)
    (ok : ¬exception w pos xs g) (bnd : o.val < w.owners) :
    actualRoot (g ∘ physical) w (widen pos) o (xs o) k = entry w pos xs g o k := by
  have a := applies w pos xs g o bnd ok
  exact agreedRoot _ _ _ _ _ _ a.1 a.2
#print axioms matchesEntry
end
end Uniform2754.Calls.Wire.Opening
