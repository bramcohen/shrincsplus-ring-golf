import HeavyColumnGuard2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {I : Type} {c n : ℕ} (k : Fin 3) (e : Names c n ↪ I)
  (x : Site) (d : Fin n → ↥shifts)

def required : Names c n → Site :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => x) (fun i => x+(d i).val))

def aligned (v : I → Ticket) :=
  ∀ i, (Event.path k (v (e i))).site 44 = required (c:=c) x d i

def passed (v : I → Ticket) :=
  Guard (fun i => Event.terminal k (v (e (.inr i)))) (Event.terminal k (v (e (.inl ()))))

theorem terminal_eq {v : I → Ticket} (h : aligned k e x d v) (i : Names c n) :
    realize (required x d i) ((drawAll k I v).2.2.2 (e i)) =
      Event.terminal k (v (e i)) := by
  rw [← h i,← drawSite k (v (e i)) 44 le_rfl]
  exact sameEnd k (v (e i))

theorem tested_eq {v : I → Ticket} (h : aligned k e x d v) :
    testColumn x d ((drawAll k I v).2.2.2 ∘ e) = if passed k e v then 1 else 0 := by
  let u := (drawAll k I v).2.2.2 ∘ e
  have a : endpoints x ((fun i => u (.inr (.inl i))),fun i => (d i,u (.inr (.inr i)))) =
      (fun i => Event.terminal k (v (e (.inr i)))) := by
    funext i
    cases i with
    | inl i => exact terminal_eq k e x d h (.inr (.inl i))
    | inr i => exact terminal_eq k e x d h (.inr (.inr i))
  have b : realize x (u (.inl ())) = Event.terminal k (v (e (.inl ()))) :=
    terminal_eq k e x d h (.inl ())
  unfold testColumn passed
  rw [a,b]

theorem bit (v : I → Ticket) (i : I) :
    ((drawAll k I v).2.2.2 i).1 = Event.turn (v i) 44 := rfl

#print axioms terminal_eq
#print axioms tested_eq
#print axioms bit
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
