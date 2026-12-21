import Uniform2754IncompleteD1TraceState
import Uniform2754IncompleteD1CaseFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q n : ℕ} {j : Fin 44}

theorem finalBusy (k : Fin 3) (x : Ticket) (y : Bucket q) (tr : Trace q n) (i : Fin q)
    (h : i ∈ busy k x y tr (n+1)) :
    LateCount.Full.Alive.Prefix.observed k x y tr (n+1) i = n+1 := by
  rcases mem_union.mp h with act|wait
  · have a := lastObs_bound (central k x y i) (logAt tr i) (n+1)
    exact le_antisymm a.1 (a.2.2 _ le_rfl (mem_active.mp act).1)
  obtain ⟨t,_,_,eq,_⟩ := (mem_filter.mp wait).2
  omega

theorem finalThreshold (k : Fin 3) (q n : ℕ) :
    entryPhase (rowFor k q n) (n+1) = firstDate n ∧ firstDate n < n+1 := by
  unfold entryPhase rowFor firstDate
  simp only [LateCount.Full.Alive.Prefix.Row.start,LateCount.Full.Alive.Prefix.Row.block]
  split_ifs <;> omega

theorem finalCount (k : Fin 3) (a : RouteCase q j)
    {s : LateCount.Full.Alive.Prefix.State}
    (entry : Entry (rowFor k q j.val) (j.val+1) s
      (busy k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2 (j.val+1)) (lastDates k a)) :
    s.count = (recent k a).card := by
  rw [entry.count,(finalThreshold k q j.val).1]
  apply congrArg Finset.card
  ext i
  rw [LateCount.Full.Alive.Prefix.mem_book,recent,recentSet,mem_filter]
  constructor
  · rintro (hit|h)
    · refine ⟨mem_univ _,?_⟩
      unfold lastDates
      rw [finalBusy _ _ _ _ _ hit]
      exact (finalThreshold k q j.val).2
    exact ⟨mem_univ _,h⟩
  exact fun h => Or.inr h.2

def stateFor (k : Fin 3) (a : RouteCase q j) :=
  pathState k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2

theorem pathCount (k : Fin 3) (a : RouteCase q j)
    (legal : LateCount.Full.Alive.Prefix.Legal k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2) :
    (stateFor k a (j.val+1)).count = (recent k a).card :=
  finalCount k a (pathFacts legal (j.val+1)).1

#print axioms pathCount
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
