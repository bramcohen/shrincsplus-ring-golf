import Uniform2754ImagesUnconditional
import Uniform2754ImagesDirectPath
import Uniform2754ImagesReceipt
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option exponentiation.threshold 600
set_option maxHeartbeats 760000
set_option maxRecDepth 6300
section
variable (h : Packet → Ans) (w : Width) (p : Position) (i : Fin 128) (x : Base)
  (t : Fin (HSize w)) (u : valid (menu h w p i x))
include u
theorem quarterSaved (c : Bool) (d : Fin 8) :
    walk h (qSite w p i x (!c) t) d = held (menu h w p i x) t c d := by
  cases c
  · exact walk_live h (quarters p (children i 1) x.2.1 x.2.2) (tickets w t).2 u.2.1.1 d
  · exact walk_live h (quarters p (children i 0) x.1.1 x.1.2) (tickets w t).1 u.1.1 d

theorem halfSaved (d : Fin 8) :
    walk h (hSite h w p i x t) d = labelOf ((menu h w p i x).2 d t) := by
  let a := menu h w p i x
  let s := halves p i (ordered (tickets w) a.1) (ordered_once _ _) (by cases w <;> decide)
  have eq : s.pair t = hSite h w p i x t := by
    have f : rebuild h (qSite w p i x false t) = labelOf (a.1.1 0 (tickets w t).1) :=
      replay h (quarters p (children i 0) x.1.1 x.1.2) _ u.1.1
    have g : rebuild h (qSite w p i x true t) = labelOf (a.1.2 0 (tickets w t).2) :=
      replay h (quarters p (children i 1) x.2.1 x.2.2) _ u.2.1.1
    change half p i (ordered (tickets w) a.1 t).1 (ordered (tickets w) a.1 t).2 = _
    rw [ordered_eq _ _ u.1.2 u.2.1.2,hSite,f,g]
  rw [←eq]
  exact walk_live h s t u.2.2.1 d
#print axioms quarterSaved
#print axioms halfSaved
end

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
