import Uniform2754HighSourceJointFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Paths Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

structure Trace where
  site : Fin 47 → Site
  dir : Fin 46 → Bool
  rank : Fin 44 → ℕ
  last : GuardWord

variable (r : Release)
def readFrom (z : Site) (x : Ticket) : Trace :=
  ⟨fun j => walk z x r.time.val (j.val-r.time.val),
    fun j => if r.time≤j then Event.turn x j.val else false,
    fun j => if r.time.val≤j.val then Event.digits x j.val else 0,Event.last x⟩

def observe (k : Fin 3) (a : Ticket) : Trace :=
  ⟨fun j => (Event.path k a).site (max j.val r.time.val),
    fun j => if r.time≤j then Event.turn a j.val else false,
    fun j => if r.time.val≤j.val then Event.digits a j.val else 0,Event.last a⟩

theorem sameTrace (k : Fin 3) {z : Site} {x a : Ticket}
    (p : (Event.path k a).site r.time.val=z) (e : holds r.prev r.cut x a) :
    observe r k a=readFrom r z x := by
  have u := r.pos
  have q : r.prev.val+1=r.time.val := by unfold Release.prev;simp;omega
  unfold observe readFrom
  congr 1
  · funext j
    have v := followTail (k:=k) e (j.val-r.time.val) (by omega)
    rw [q,p,show r.time.val+(j.val-r.time.val)=max j.val r.time.val by omega] at v
    exact v
  · funext j
    split
    next b =>
      have h : r.prev<j := by change r.prev.val<j.val;change r.time.val≤j.val at b;omega
      exact (e.1 j h).symm
    rfl
  · funext j
    split
    next b => exact (copyDigit r.prev r.cut e j.val (by unfold Release.cut;omega)).symm
    rfl
  · have h : (splitRanks x.2).2=(splitRanks a.2).2 := e.2.2
    unfold Event.last
    rw [h]

theorem continuation {n : ℕ} (R : Fin n → Release) (k : Fin 3) (z : Fin n → Site)
    (H : Fin n → Ticket → Prop) (past : preserved R H) (T : (Fin n → Trace) → Prop) :
    probability (fun x => history (fun i a => H i a ∧ (Event.path k a).site (R i).time.val=z i) x ∧
        T (fun i => observe (R i) k (x i))) =
    (∏ i, probability (fun a => H i a ∧ (Event.path k a).site (R i).time.val=z i)) *
      probability (fun y : Bucket n => T (fun i => readFrom (R i) (z i) (y i))) := by
  apply separatePins R k z H _ _ past
  intro a y _ h e
  exact iff_of_eq (congrArg T (funext fun i => sameTrace (R i) k (h i) (e i)))
#print axioms continuation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
