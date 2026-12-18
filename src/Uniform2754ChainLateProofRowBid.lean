import Uniform2754ChainLateProofRowMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths
def cutEvent (k : Fin 3) (x y : Ticket) (r t : ℕ) : Reentry.Event :=
  if t < r then event (Event.path k y) (Event.path k x) t else .silent

theorem bidAt (k : Fin 3) (x y : Ticket) (r t u : ℕ) (h : Event.digits x t ≤ u) :
    (t < r ∧ provides k x y t) ↔
      Event.digits x t < (cutEvent k x y r t).bid u (Event.digits y t) := by
  by_cases lt : t < r
  · rw [cutEvent,if_pos lt,Reentry.event,Reentry.bidEq,provides,Sibling,(Event.path k y).follows]
    split_ifs <;> simp_all <;> omega
  · simp [cutEvent,lt,Reentry.Event.bid]

theorem rowHit (k : Fin 3) (b : Fin 11) (q : Fin n → Choice)
    (z : Row (Fin n) b) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (i : Fin 4)
    (hx : Event.digits x (4*b.val+i.val) = vec b.val z.2 i)
    (hy : ∀ l, Event.digits (y l) (4*b.val+i.val) = vec b.val (z.1 l) i)
    (slot : ∀ l, cutEvent k x (y l) (r l) (4*b.val+i.val) = (q l).run.atSlot i.val) :
    localHit k x y r (4*b.val+i.val) ↔ hitAt b q z i := by
  have h : Event.digits x (4*b.val+i.val) ≤ Paths.cap b.val := by
    rw [hx]
    exact Paths.bounded b.val z.2 (4*b.val+i.val)
  unfold localHit hitAt
  apply exists_congr
  intro l
  rw [bidAt k x (y l) (r l) _ _ h,slot,hx,hy]
#print axioms bidAt
#print axioms rowHit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
