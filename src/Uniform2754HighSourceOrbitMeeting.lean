import Uniform2754HighSourceOrbitTwin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable (t : Fin 46) (x z : Ticket)

def pin (v : Bool) : Ticket :=
  if Event.turn z t.val = (if v then Event.turn x t.val else !(Event.turn x t.val))
  then z else invert t z

theorem pinTurn (v : Bool) :
    Event.turn (pin t x z v) t.val = if v then Event.turn x t.val else !(Event.turn x t.val) := by
  cases v <;> simp only [pin,if_true,Bool.false_eq_true,if_false] <;>
    cases a : Event.turn z t.val <;> cases b : Event.turn x t.val <;> simp [invertTime,a,b]
theorem pinMatch (v : Bool) (cut : ℕ) :
    Event.turn (pin t x z v) t.val=Event.turn (virtualTicket t cut x z v) t.val ∧
    holds t cut (virtualTicket t cut x z v) (pin t x z v) := by
  constructor
  · rw [pinTurn]
    cases v <;> simp [virtualTicket,edge,invertTime]
  have u := independent t cut x z v
  unfold pin
  generalize (if v then Event.turn x t.val else !(Event.turn x t.val))=r
  split
  · exact u
  have e := invertHolds t cut z
  exact ⟨fun j h => (u.1 j h).trans (e.1 j h).symm,
    fun j h => (u.2.1 j h).trans (e.2.1 j h).symm,u.2.2.trans e.2.2.symm⟩

theorem both (f : Ticket → ℚ) :
    avg (fun a => f (pin t x a false)) + avg (fun a => f (pin t x a true))=avg f+avg f := by
  let e := Function.Involutive.toPerm (invert t) (invertTwice t)
  have s : avg (fun a => f (invert t a)) = avg f := sameAvg e f
  have h : (fun a => f (pin t x a false)+f (pin t x a true)) =
      (fun a => f (invert t a)+f a) := by
    funext a
    unfold pin
    cases Event.turn a t.val <;> cases Event.turn x t.val <;> simp [add_comm]
  rw [←avgPlus,h,avgPlus,s]

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u) (A : Ticket → Demands u C n)

def bookedSide (v : Bool) (r : Ticket) : Demands u C n :=
  fun a d s e g j b => A (pin (clock s i hi) x r v) a d s e g j b

theorem paired :
    combine k i y u C (blend k i y u C A) (blend k i y u C A) =
    combine k i y u C (blend k i y u C (bookedSide x k i hi y u C A false))
      (blend k i y u C (bookedSide x k i hi y u C A true)) := by
  funext a d s e g j b
  exact (both (clock s i hi) x (fun r => A r a d s e g j b)).symm
#print axioms paired
#print axioms pinMatch
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
