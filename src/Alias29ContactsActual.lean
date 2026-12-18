import Alias29ContactsBundle
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)
def coreWord (z : Core k) : Word44 := ((routeOf k z).site 0,z.2)
def ordinaryEvent (a : H → Ticket) (r : Ticket) :=
  (∀ t < 44, Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t) ∧
  Guard (Event.terminal k ∘ a) (Event.terminal k r)

variable (a : H → Ticket)
def helpers := paths (routeOf k ∘ (drawAll k H a).1)
def keys := stripDigits (drawAll k H a).2.1

omit [Fintype H] [DecidableEq H] in
theorem ordinarySame (r : Ticket) (t : ℕ) (ht : t < 44) :
    Direct (helpers k a) (fromRoute (coreWord k (draw k r).1))
      (keys k a) (Paths.ordinary (draw k r).2.1) t ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) t := by
  have h (j : H) (t : ℕ) (l : t ≤ 44) :
      (helpers k a).pos j t = (Event.tapes k a).pos j t := drawSite k (a j) t l
  have d (j : H) : (helpers k a).dir j t = (Event.tapes k a).dir j t := sameDir k (a j) t ht
  have e : Sibling (fromRoute (coreWord k (draw k r).1)) t = Sibling (Event.path k r) t := by
    change Sibling (routeOf k (draw k r).1) t = _
    rw [Sibling,Sibling,drawSite k r t ht.le,sameDir k r t ht]
    rfl
  simp only [Direct,Visited,GoodSend,h _ _ ht.le,h _ _ ht,d,e]
  rfl

omit [DecidableEq H] in
theorem eventSame (r : Ticket) :
    ordinaryEvent k a r ↔
      (draw k r).2.1 ∈ good (helpers k a) (keys k a) (coreWord k (draw k r).1) ∧
      Guard (Event.terminal k ∘ a)
        (realize ((routeOf k (draw k r).1).site 44) (draw k r).2.2.1) := by
  rw [ordinaryEvent,sameEnd,passes]
  exact and_congr (forall_congr' (fun t => forall_congr' (ordinarySame k a r t) |>.symm)) Iff.rfl

def observed (v : Word44) :=
  (guardData (routeOf k ∘ (drawAll k H a).1)).g v (drawAll k H a).2.2.2
theorem guardObserved (z : Core k) :
    observed k a (coreWord k z) = avg (fun c => Masks.ind
      (Guard (Event.terminal k ∘ a) (realize ((routeOf k z).site 44) c))) := by
  have e : (fun h => decode h (couple ((fun j => ((routeOf k ∘ (drawAll k H a).1) j).site 44),
      (drawAll k H a).2.2.2) h)) = Event.terminal k ∘ a := by
    funext h
    exact sameEnd k (a h)
  unfold observed
  simp only [guardData,PhysicalRanks.fraction,Masks.pass,e,avg,cardColumn,sum_div,PhysicalRanks.uniform,Nat.cast_ofNat]
  apply sum_congr rfl
  intro c _
  rw [one_div,div_eq_mul_inv,mul_comm]
  rfl
#print axioms eventSame
#print axioms guardObserved
end
end Short2755.Primary.RootGame.Alias29.Reentry
