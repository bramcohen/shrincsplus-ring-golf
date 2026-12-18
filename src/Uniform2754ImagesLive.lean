import Uniform2754ImagesDirectPath
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 6300
set_option exponentiation.threshold 600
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
end Uniform2754.Calls.Wire.Opening
