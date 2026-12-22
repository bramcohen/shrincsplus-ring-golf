import Uniform2754CompleteCost
import Uniform2754CompleteSeam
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

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {s d : ℕ}

theorem placedRanks (i : Fin n) (a : Bucket n) (v : Ticket) (r : Fin n) :
    ((place i p s s k x a v).1 r).2 = (a r).2 := by
  by_cases e : r = i
  · subst r
    simp only [place,lt_self_iff_false,if_false,insertPair,Function.update_self,couple,
      exchange,graft,Wide.ranks]
    unfold twins
    split
    · exact Wide.ranks ..
    rfl
  simp only [place,lt_self_iff_false,if_false,insertPair,Function.update_of_ne e]

theorem keepPair (i : Fin n) (a : Bucket n) (v : Ticket) (A : Bool → Contacts.Path) :
    splitPair (Event.path k ∘ (place i p s s k x a v).1) i A =
      splitPair (Event.path k ∘ a) i A := by
  funext r
  cases r with
  | none => rfl
  | some r =>
    by_cases e : r = i
    · simp [splitPair,e]
    simp only [splitPair,if_neg e,Function.comp_apply,place,lt_self_iff_false,
      if_false,insertPair,Function.update_of_ne e]

def seam (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) (x : Ticket)
    (w : Bucket n × Ticket) :=
  let d := stopIndex p.val s w.2
  let y := force p.val d (len s d) x
  d = s → routed k p s y i w.1
    (recoverPair p.val (p.val+1+s) y ((firstFrame k y p.val).turnBit false) (w.1 i,w.2))

theorem placedSeam (i : Fin n) (hi : p.val+1+s < 44) (small : s ≤ 8) (hd : d ≤ s)
    (a : Bucket n) (z : Ticket)
    (start : (firstFrame k x p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s)) :
    let y := force p.val d (len s d) x
    Reentry.Uniform2754.HighSource.suffix k n y p.val a →
      seam i p s k x (place i p s d k y a (force p.val d (len s d) z)) := by
  intro y ok
  have high : p.val+1+s < 46 := by omega
  unfold seam
  rw [placedStop i hd high]
  try dsimp only
  intro e
  subst d
  have q := (forcedPast k p.val s (len s s) x).1
  have mark : (firstFrame k y p.val).atSite s
      ((Event.path k (a i)).site (p.val+1+s)) (1024+size s) := by
    unfold y
    rw [pastFrame q]
    exact start
  rw [survivor i high k y a (force p.val s (len s s) z)]
  unfold routed
  rw [keepPair]
  simp only [Event.digits,placedRanks]
  exact routeValid i a (force p.val s (len s s) z) small hi mark ok

#print axioms placedSeam
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
