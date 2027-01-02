import SignLogCapMomentPaidCanonicalBoot2752
import SignLogCapMomentPaidTimedPrefix2752
import SignLogRetainedBankStopped2752
import SignLogCapMomentCutQueries2752

/-! The top bank belongs to the actual first canonical scan.
See docs/reduction/SharedPaidInitialBank2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open SignerLog.Scan.TargetStages (startup)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrom PassedHistory)
open Uniform2752.Asked (calls)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

/-- A stopped prefix cannot have reached its cut at any earlier raw fuel. -/
theorem stopped_prefix_before_cut {im : Image} {h : Hash} {C : MachineState → Prop}
    {s t : MachineState} {n k : ℕ} (path : Prefix im h C s t n) (before : k < n) :
    ¬ C (evalWithAnswerFn h (execute im k s)).state := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    obtain ⟨outside,instr,op,step⟩ := path.split
    cases k with
    | zero => rw [evaluated_execute_zero]; exact outside
    | succ k =>
      have short : k < n := by omega
      rcases step with ⟨ecall,mode,valid⟩ | ⟨u,ordinary⟩
      · subst instr
        have next := (Prefix.hash (h := h) outside op mode valid).cancel path
        rw [evaluated_hash_step h k op mode valid, Execution.charge_state]
        exact ih next short
      · have next := (Prefix.ordinary (h := h) outside op ordinary).cancel path
        rw [evaluated_ordinary_step h k op ordinary, Execution.charge_state]
        exact ih next short

/-- The first canonical live scan has the bank of its exact returned tree. -/
theorem canonical_initial_data_with_scan {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) 0 x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) 0 x) ∧
      HistoricalAt sk (treeK sk) (markK sk) 0 x ∧ PassedAt sk (treeK sk) (markK sk) 0 x ∧
      BeforeScanAt sk (treeK sk) (markK sk) 0 x := by
  obtain ⟨p,pick,mark,returned,_,_⟩ := canonical_paid_startup sk x live
  let h := hashOf x
  let n := frontSteps sk x.1 h
  have kept := (returned.initialKept_exact pick).2.1
  obtain ⟨frame,room,common,_⟩ := returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  obtain ⟨same,ticks⟩ := boot_before_scan frame.pc (by omega)
  obtain ⟨_,steps,bootCalls,path,trace⟩ := startup_first_with_path frame.pc limit
    (by rw [same]; exact frame.state) (by rw [same]; exact frame.counter)
    (by rw [same]; exact frame.paid)
  have nlimit : n < CYCLE_LIMIT := by
    change frontSteps sk x.1 h < CYCLE_LIMIT
    rw [steps,ticks]
    exact room.trans_lt (by decide +kernel)
  obtain ⟨⟨openEnd,endState⟩,raw⟩ := TimedCalls.of_stopped_at_length path trace
  have state : runState sub sk x n = evalWithAnswerFn h (startup sk x.1) := endState
  have liveN : runOpen sub sk x n := openEnd
  have ready : readyOf sub sk (treeK sk) (markK sk) x 0 0 (runState sub sk x n) := by
    change LogCap.Ready (entryOf sub sk x) (treeK sk x) h (markK sk x) 0 0 (runState sub sk x n)
    rw [state,mark]
    exact ⟨[],kept.1⟩
  let P := fun r => r < CYCLE_LIMIT ∧ runOpen sub sk x r ∧
    readyOf sub sk (treeK sk) (markK sk) x 0 0 (runState sub sk x r)
  have hit : ∃ r, P r := ⟨n,nlimit,liveN,ready⟩
  have time : cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) 0 x = n := by
    unfold cutTime Cuts.time
    rw [Cuts.cutAt, dif_pos hit]
    change Nat.find hit = n
    refine le_antisymm (Nat.find_min' hit ⟨nlimit,liveN,ready⟩) ?_
    by_contra earlier
    have short : Nat.find hit < n := by omega
    have off := stopped_prefix_before_cut path short
    obtain ⟨_,candidate⟩ := (Nat.find_spec hit).2.2
    exact off candidate.pc
  have read : readAt sub sk (treeK sk) (markK sk) 0 x = calls h (startup sk x.1) := by
    unfold readAt
    rw [time]
    have eq := raw 0
    rw [Nat.zero_add] at eq
    change _ = _ ++ [] at eq
    simpa only [List.append_nil] using eq
  have classified : ∀ q ∈ readAt sub sk (treeK sk) (markK sk) 0 x,
      SignerLog.Scan.TargetStages.common q := by
    rw [read,bootCalls]
    exact common
  refine ⟨?_,?_,?_,?_⟩
  · unfold cutState
    rw [time,state]
    exact kept.2
  · intro q mem
    exact .inr (.inl (classified q mem))
  · have chosen := fsAt_scanAt sub sk (treeK sk) (markK sk) live
    change ScanAt (entryOf sub sk x) (treeK sk x) h (markK sk x)
      (fsAt sub sk (treeK sk) (markK sk) 0 x) 0 j.val
      (runState sub sk x (cutTime sub sk (readyOf sub sk (treeK sk) (markK sk)) 0 x)) at chosen
    rw [time,state] at chosen
    exact PassedHistory.transfer kept.1.both chosen.both (by intro _ mem; cases mem)
  · intro q mem
    exact .inr (.inr (classified q mem).1)

theorem canonical_initial_data {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) 0 x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) 0 x) ∧
      HistoricalAt sk (treeK sk) (markK sk) 0 x ∧ PassedAt sk (treeK sk) (markK sk) 0 x := by
  obtain ⟨bank,history,passes,_⟩ := canonical_initial_data_with_scan sk x live
  exact ⟨bank,history,passes⟩

theorem canonical_initial_bank {D : Finset Query} (sk : SecretKey) (x : Sample D)
    {j : Level} (live : liveAt sub sk (treeK sk) (markK sk) 0 x = some j) :
    BankFrom (treeK sk x) (cutState sub sk (treeK sk) (markK sk) 0 x) :=
  (canonical_initial_data sk x live).1

#print axioms stopped_prefix_before_cut
#print axioms canonical_initial_data
#print axioms canonical_initial_bank

end
end Alias29.U2752.LogCap.Price
