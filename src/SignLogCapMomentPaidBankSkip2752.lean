import SignLogRetainedBankEdge2752
import SignLogCapMomentSkipRoute2752
import SignLogCapMomentSkipClock2752
import SignLogCapMomentSharedContinuation2752
import SignLogCapMomentCutQueries2752

/-! The actual next canonical state keeps the retained bank after a skip.
See docs/reduction/SharedPaidBankSkip2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrom ScanKept PassedHistory)
open Uniform2752.Digest (Mark)
open Uniform2752.Asked (calls calls_map)
open Uniform2752.GiveUp.Phys (selectPhys)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000

/-- Transport the retained bank through a canonical no-payment edge. -/
theorem canonical_data_skip_with_calls {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark) {x : Sample D} {i : ℕ} {j k : Level}
    (live : liveAt sub sk tree mark i x = some j) (next : liveAt sub sk tree mark (i+1) x = some k)
    (skip : kindAt sub sk tree mark i x = .skip)
    (bank : BankFrom (tree x) (cutState sub sk tree mark i x)) :
    BankFrom (tree x) (cutState sub sk tree mark (i+1) x) ∧
      (HistoricalAt sk tree mark i x ∧ PassedAt sk tree mark i x →
        HistoricalAt sk tree mark (i+1) x ∧ PassedAt sk tree mark (i+1) x) ∧
      ScanStepCalls sk tree mark i x := by
  let c := cutTime sub sk (readyOf sub sk tree mark) i x
  let d := cutTime sub sk (readyOf sub sk tree mark) (i+1) x
  have first := trace_cut_ready sub sk (readyOf sub sk tree mark) i x j live
  have second := trace_cut_ready sub sk (readyOf sub sk tree mark) (i+1) x k next
  obtain ⟨_,nextScan⟩ := second.2.2
  have levels : j.val ≤ k.val := by
    rcases live_succ_level_choice sk tree mark live next with rfl | eq
    · exact le_rfl
    · omega
  have active : Active (i+1) j.val := by
    have right := nextScan.live.2
    exact ⟨j.isLt,by omega⟩
  have scan := fsAt_scanAt sub sk tree mark live
  have kept : ScanKept (entryOf sub sk x) (tree x) (hashOf x) (mark x)
      (fsAt sub sk tree mark i x) i j.val (cutState sub sk tree mark i x) := ⟨scan,bank⟩
  have kind : physKind sub sk tree mark i x = .skip := by
    unfold kindAt at skip
    cases e : physKind sub sk tree mark i x <;> rw [e] at skip <;> first | rfl | cases skip
  have none : selectPhys (mark x) (fsAt sub sk tree mark i x) (scanReply sub sk i x) = none :=
    (SignerLog.History.kind_skip _ _ _).mp kind
  obtain ⟨t,n,_,steps,bankAt⟩ := (edgeKept_with_skip_steps kept).2 none active
  let b := c + (13+n)
  let h := hashOf x
  have tail := steps.execute 0
  rw [Nat.zero_add] at tail
  have result : (evalWithAnswerFn h (execute image (13+n) (runState sub sk x c))).exit = .unfinished ∧
      (evalWithAnswerFn h (execute image (13+n) (runState sub sk x c))).state = t ∧
      (evalWithAnswerFn h (execute image (13+n) (runState sub sk x c))).compressions = 1 := by
    rw [show 13+n = n+1+12 by omega, (LogCap.call scan).execute h n]
    change ((evalWithAnswerFn h (execute image n _)).charge _ 1).exit = _ ∧
      ((evalWithAnswerFn h (execute image n _)).charge _ 1).state = _ ∧
      ((evalWithAnswerFn h (execute image n _)).charge _ 1).compressions = _
    rw [tail, evalWithAnswerFn_map, evaluated_execute_zero]
    exact ⟨rfl,rfl,rfl⟩
  have atB : runAt sub sk x b =
      (evalWithAnswerFn h (execute image (13+n) (runState sub sk x c))).charge
        (runAt sub sk x c).cycles (runAt sub sk x c).compressions := by
    unfold b runAt
    rw [evaluated_execute_split]
    exact if_pos first.2.1
  have openB : runOpen sub sk x b := by
    unfold runOpen
    rw [atB]
    exact result.1
  have stateB : runState sub sk x b = t := by
    unfold runState
    rw [atB]
    exact result.2.1
  have fee : runBlocks sub sk x b = runBlocks sub sk x c + 1 := by
    change (runAt sub sk x b).compressions = _
    rw [atB]
    change runBlocks sub sk x c + (evalWithAnswerFn h (execute image (13+n) (runState sub sk x c))).compressions = _
    rw [result.2.2]
  have readyB : readyOf sub sk tree mark x (i+1) j.val (runState sub sk x b) := by
    rw [stateB]
    exact ⟨_,bankAt.1⟩
  have quiet {r level : ℕ} (lo : c < r) (hi : r < b) (op : runOpen sub sk x r) :
      ¬ readyOf sub sk tree mark x (i+1) level (runState sub sk x r) := by
    intro mid
    exact no_mid_scan sk tree mark first.2.1 first.2.2 fee.le (.inl ⟨openB,readyB⟩) lo hi op mid
  have cut := cutAt_of_live sk tree mark live
  have cutNext := cutAt_of_live sk tree mark next
  have later : c < d := Cuts.cutAt_succ cut cutNext
  have bd : b ≤ d := by
    by_contra hbad
    exact quiet later (Nat.lt_of_not_ge hbad) second.2.1 second.2.2
  have small : b < CYCLE_LIMIT := bd.trans_lt second.1
  obtain ⟨_,hit⟩ := Cuts.next_at cut (show c < b by dsimp only [b]; omega) small openB (.inl readyB)
    (fun _ lo hi _ op => fun candidate => candidate.elim (quiet lo hi op) (quiet lo hi op))
  have time : d = b := by
    change Cuts.time (readyOf sub sk tree mark x) (runOpen sub sk x) (runState sub sk x) CYCLE_LIMIT (i+1) = b
    unfold Cuts.time
    rw [hit] <;> rfl
  have onlyScan : calls h (execute image (13+n) (runState sub sk x c)) = [scanQuery sub sk i x] := by
    rw [scan_raw_calls scan n,tail,calls_map]
    rfl
  have raw := next_readAt_split sk tree mark i x
    (show d = c+(13+n) from time) first.2.1
  refine ⟨?_,?_,?_⟩
  · change BankFrom (tree x) (runState sub sk x d)
    rw [time,stateB]
    exact bankAt.2
  · rintro ⟨old,passes⟩
    have canonical := fsAt_scanAt sub sk tree mark next
    change ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x)
      (fsAt sub sk tree mark (i+1) x) (i+1) k.val (runState sub sk x d) at canonical
    rw [time,stateB] at canonical
    constructor
    · unfold HistoricalAt
      rw [raw,onlyScan]
      exact HistoricalQueries.transfer bankAt.1.both canonical.both
        (HistoricalQueries.append old (HistoricalQueries.scan sk x i))
    · exact PassedHistory.transfer bankAt.1.both canonical.both passes
  · refine ⟨[],by rw [raw,onlyScan],?_⟩
    intro q mem
    cases mem

theorem canonical_data_skip {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark) {x : Sample D} {i : ℕ} {j k : Level}
    (live : liveAt sub sk tree mark i x = some j) (next : liveAt sub sk tree mark (i+1) x = some k)
    (skip : kindAt sub sk tree mark i x = .skip)
    (bank : BankFrom (tree x) (cutState sub sk tree mark i x)) :
    BankFrom (tree x) (cutState sub sk tree mark (i+1) x) ∧
      (HistoricalAt sk tree mark i x ∧ PassedAt sk tree mark i x →
        HistoricalAt sk tree mark (i+1) x ∧ PassedAt sk tree mark (i+1) x) := by
  obtain ⟨retained,history,_⟩ := canonical_data_skip_with_calls sk tree mark live next skip bank
  exact ⟨retained,history⟩

theorem canonical_bank_skip {D : Finset Query} (sk : SecretKey)
    (tree : Sample D → MachineState) (mark : Sample D → Mark) {x : Sample D} {i : ℕ} {j k : Level}
    (live : liveAt sub sk tree mark i x = some j) (next : liveAt sub sk tree mark (i+1) x = some k)
    (skip : kindAt sub sk tree mark i x = .skip)
    (bank : BankFrom (tree x) (cutState sub sk tree mark i x)) :
    BankFrom (tree x) (cutState sub sk tree mark (i+1) x) :=
  (canonical_data_skip sk tree mark live next skip bank).1

#print axioms canonical_data_skip
#print axioms canonical_bank_skip

end
end Alias29.U2752.LogCap.Price
