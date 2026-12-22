import Uniform2754CompletePlacement
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

open Reentry.Partial
variable {s u : ℕ} {p : Fin 44}

def stopIndex (j s : ℕ) (v : Ticket) := (someStop j s v).choose

theorem readStop (hd : d ≤ s) (v : Ticket)
    (same : accepts j s d v) : stopIndex j s v = d :=
  uniqueStop (Nat.le_of_lt_succ (mem_range.mp (someStop j s v).choose_spec.1))
    hd (someStop j s v).choose_spec.2 same

/-- Undo the relative bit convention and the suffix swap in reverse
order. Neither operation reads the first ticket's rank word. -/
def recoverPair (j t : ℕ) (x : Ticket) (out : Bool) (z : Ticket × Ticket) :=
  twins t out (exchange t (z.1,encode j t x z.2))

theorem recoverCouple (lo : j < t) (hi : t < 46) (x : Ticket) (out : Bool)
    (z : Ticket × Ticket) :
    recoverPair j t x out (couple j t x out z) = z := by
  simp only [recoverPair,couple,encodeSelf lo hi,Prod.mk.eta,exchangeSelf,twinsSelf out hi]

theorem placedStop (i : Fin n) (hd : d ≤ s) (hi : p.val+1+s < 46)
    (k : Fin 3) (y : Ticket) (a : Bucket n) (v : Ticket) :
    stopIndex p.val s (place i p s d k y a (force p.val d (len s d) v)).2 = d := by
  apply readStop hd
  have lim : p.val+1+len s d ≤ p.val+1+s := by unfold len;omega
  have pat := forced p.val d (len s d) v (lim.trans hi.le)
  unfold place
  split
  · exact pat
  exact (samePattern lim hi y _ (a i,force p.val d (len s d) v)).mpr pat

theorem survivor (i : Fin n) (hi : p.val+1+s < 46) (k : Fin 3) (y : Ticket)
    (a : Bucket n) (v : Ticket) :
    let w := place i p s s k y a v
    recoverPair p.val (p.val+1+s) y ((firstFrame k y p.val).turnBit false)
      (w.1 i,w.2) = (a i,v) := by
  simp only [place,lt_self_iff_false,if_false,insertPair,Function.update_self,Prod.mk.eta]
  exact recoverCouple (by omega) hi _ _ _

#print axioms placedStop
#print axioms survivor
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
