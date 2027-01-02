import HeavyNearName2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (l : Timeline) (N : Fin 5) (x : Core k) (u : Index k l N q)
  (i : Fin q) (t : ℕ)

def located := (routeOf k (u.1 i).1).site t =
  source ((routeOf k x).site t) ((routeOf k x).dir t)

def joins := (routeOf k (u.1 i).1).dir t = !((routeOf k x).dir t)

variable (a : Bucket q) (hr : (Reentry.draw k r).1 = x)
  (ha : (Reentry.draw k (a i)).1 = (u.1 i).1) (ht : t < 44)
include hr ha ht in
theorem located_iff :
    located k l N x u i t ↔
      (Event.path k (a i)).site t = source ((Event.path k r).site t) (Event.turn r t) := by
  rw [located,← ha,← hr,drawSite k _ t ht.le,drawSite k _ t ht.le,sameDir k _ t ht]

include hr ha ht in
theorem joins_iff :
    joins k l N x u i t ↔ Event.turn (a i) t = !(Event.turn r t) := by
  rw [joins,← ha,← hr,sameDir k _ t ht,sameDir k _ t ht]

include hr ha ht in
theorem arrives (h : located k l N x u i t) :
    a i ∈ arrival k r t ↔ joins k l N x u i t := by
  rw [joins_iff k r l N x u i t a hr ha ht]
  exact enters k r (a i) t ((located_iff k r l N x u i t a hr ha ht).mp h)

theorem stored (s : Source q) (c : List Arc → ℕ) (d : Fin N.val → ↥shifts)
    (S : Finset (Fin q)) (pos : 0 < priceAt s k j l c N d x S u)
    (hj : j < 36) (m : Fin 6) (zero : zeros (take j hj x.2) (m.val+1) = true)
    (hi : Named u.2.2 m.val i) :
    located k l N x u i (j+1+m.val) := by
  obtain ⟨p,v,hv,_,_,_,pass⟩ := exists_trial s k j l c N d x S u pos
  have h := (mem_filter.mp hv).2.1
  have target : (Reentry.draw k (unpack q v).2).1 = x := congrFun h (.inl ())
  apply (located_iff k (unpack q v).2 l N x u i (j+1+m.val) (unpack q v).1 target
    (congrFun h (.inr i)) (by omega)).mpr
  exact locate k _ j u.2.2 _ hj m.isLt (by unfold zeroPrefix; rw [target]; exact zero) i hi pass
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.located_iff
#print axioms MarkerTerms.NearArc.joins_iff
#print axioms MarkerTerms.NearArc.arrives
#print axioms MarkerTerms.NearArc.stored
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
