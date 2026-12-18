import Uniform2754ImagesWalk
import Uniform2754ImagesOwnerOpen
namespace Uniform2754.Calls.Wire.Opening
open Alias29.Shortage (Ans)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option exponentiation.threshold 600
variable (h : Packet → Ans) (w : Width) (p : Position)
def qSite (i : Fin 128) (x : Base) (c : Bool) (t : Fin (HSize w)) :=
  quarter p (children i (index c)) (pick c (tickets w t)) (pick c x).1 (pick c x).2
def hSite (i : Fin 128) (x : Base) (t : Fin (HSize w)) :=
  half p i (rebuild h (qSite w p i x false t)) (rebuild h (qSite w p i x true t))

theorem localCheck (i : Fin 128) (x : Base) (t : Fin (HSize w)) (c : Bool) (d : Fin 8) :
    joinAt h p i c (pick c x) (pick c (tickets w t)) d
      (walk h (qSite w p i x (!c) t) d) = rebuild h (hSite h w p i x t) := by
  have a := resume h (qSite w p i x (!c) t) d
  change continueAt h p 1 (children i (index (!c))) d _ = _ at a
  unfold joinAt
  dsimp only
  rw [a]
  cases c <;> rfl

variable (o : Fin 64) (x : Base × Base) (k : Fin (rootCount w))
def sideSite (b : Bool) := hSite h w p (sub o (index b)) (pick b x) (pick b (rootTickets w k))
def chosenSite (b c : Bool) := qSite w p (sub o (index b)) (pick b x) c (pick b (rootTickets w k))
def record (b c : Bool) (d e : Fin 8) : Saved :=
  ⟨pick c (tickets w (pick b (rootTickets w k))),
    walk h (chosenSite w p o x k b (!c)) d,walk h (sideSite h w p o x k (!b)) e⟩
def actualRoot := finish h p o (rebuild h (sideSite h w p o x k false))
  (rebuild h (sideSite h w p o x k true))

theorem verifyAny (b c : Bool) (d e : Fin 8) :
    check h p o b c (pick c (pick b x)) d e (record h w p o x k b c d e) =
      actualRoot h w p o x k := by
  have a := resume h (sideSite h w p o x k (!b)) e
  let i := sub o (index (!b))
  change continueAt h p 0 ⟨i.val,by omega⟩ e _ = _ at a
  simp only [check,record,chosenSite]
  rw [localCheck,a]
  cases b <;> rfl
#print axioms verifyAny
end
end Uniform2754.Calls.Wire.Opening
