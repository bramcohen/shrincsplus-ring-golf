import Uniform2752LargeFirstReadKeys

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {q : ℕ} (p : Tariff) (k : Fin 3) (t : Timeline) (r : Ticket)
    (S : Finset (Fin q)) (c : Change) (labels : Fin 11 → Option (Fin q))
    (x : p.History k t c) (y : (z : Fin 11) → Naming q t c z)
    (fallback : Fin q) (v : Fin q → Donor.Tape45 (Event.width k))

theorem run_times (i : Runs t c) :
    4*(runBlock t c i).val ≤ (p.runPoint k t r c x i).start ∧
      (p.runPoint k t r c x i).start < (p.runPoint k t r c x i).finish ∧
      (p.runPoint k t r c x i).finish ≤ 4*((runBlock t c i).val+1) := by
  rcases i with i|i|i
  · simp only [runBlock,runPoint,Sum.elim_inl,entryPoint,Rank.entryInterval]
    omega
  · have lo := (Rank.readEnd_cut (Rank.window (Event.path k r) (4*i.1.val))
      ((x i.1).2.2.1 i.2).1.val.succ ((x i.1).2.2.1 i.2).2.2).1
    simp only [runBlock,runPoint,Sum.elim_inl,Sum.elim_inr,extraPoint,
      Rank.incomingInterval,extraTurn,Rank.extraEnd]
    simp only [Fin.val_succ] at lo
    have := ((x i.1).2.2.1 i.2).1.val.isLt
    omega
  have lo := (Rank.readEnd_cut (Rank.window (Event.path k r) (4*i.1.val))
    ((compulsory c i.1).getD 0).succ ((x i.1).2.2.2 i.2).2).1
  simp only [runBlock,runPoint,Sum.elim_inr,fixedPoint,Rank.incomingInterval,Rank.fixedEnd]
  simp only [Fin.val_succ] at lo
  have := ((compulsory c i.1).getD 0).isLt
  omega

theorem run_stop (i : Runs t c) : (p.runPoint k t r c x i).finish ≤ 44 := by
  have bound := (p.run_times k t r c x i).2.2
  have := (runBlock t c i).isLt
  omega

theorem run_before (i j : Runs t c) (lt : runBlock t c i < runBlock t c j) :
    (p.runPoint k t r c x i).finish ≤ (p.runPoint k t r c x j).start := by
  have endAt := (p.run_times k t r c x i).2.2
  have start := (p.run_times k t r c x j).1
  omega

#print axioms run_times
#print axioms run_before
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
