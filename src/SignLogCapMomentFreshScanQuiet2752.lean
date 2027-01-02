import SignLogCapMomentStageSettlement2752
import SignLogCapScan2752
import EvaluatedExecuteSplit

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (sub)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Alias29.Contest.SaltWire.Machine (Call)
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem scan_prefix_certificate (k : Fin 13) :
    ∃ r : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result,
      symRun {} (0x000c8913 :: scanCode) 0x1238 k.val = some r ∧ r.steps = k.val ∧
      r.pc = .c (0x1238 + 4 * BitVec.ofNat 64 k.val) ∧ ∀ s, r.obligs s := by
  fin_cases k <;> exact ⟨_, rfl, rfl, rfl, fun _ => True.intro⟩

private theorem scan_call_of_pc {s : MachineState} (pc : s.pc = 0x1238) :
    Call SignerLog.image s (Signer.Scan.atHash s) 12 12 (hashInput (Signer.Scan.atHash s)) := by
  have copy : fetch SignerLog.image s = some (.base (.ADDI .x18 .x25 0)) :=
    (CodeAt.fetch_at Signer.Scan.Log.copy_at' 0 _ rfl s pc).trans rfl
  have copied : (Signer.Scan.copied s).pc = 0x123c := congrArg (· + 4) pc
  have prep := symRun_sound Signer.Scan.prepare Signer.Scan.Log.salt_at'
    (Signer.Scan.copied s) copied True.intro
  have hash_op := symRun_ecall Signer.Scan.prepare Signer.Scan.Log.salt_at'
    (Signer.Scan.copied s) True.intro rfl
  have valid := hashArgumentsValid_of (Signer.Scan.atHash s) 4096 4160 1 rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨.step copy rfl prep, ⟨hash_op, rfl, valid, rfl⟩, rfl, rfl⟩

private theorem local_scan_pc {s : MachineState} {h : Hash} {k : ℕ} (at_scan : s.pc = 0x1238)
    (small : k ≤ 13) :
    (evalWithAnswerFn h (execute SignerLog.image k s)).state.pc = 0x1238 + 4 * BitVec.ofNat 64 k := by
  rcases Nat.lt_or_eq_of_le small with before | rfl
  · have code : CodeAt SignerLog.image 0x1238 (0x000c8913 :: scanCode) :=
      CodeAt.sub Signer.Scan.Log.body_at' 0 13 (by decide)
    obtain ⟨r, cert, steps, pc, obligations⟩ := scan_prefix_certificate ⟨k, before⟩
    have path : Steps SignerLog.image s k r.cycles (r.toState s) := by
      have run := symRun_sound cert code s at_scan (obligations s)
      simpa only [steps] using run
    have execute_prefix := path.execute 0
    rw [Nat.zero_add] at execute_prefix
    rw [execute_prefix, evalWithAnswerFn_map, evaluated_execute_zero]
    change r.pc.eval s = 0x1238 + 4 * BitVec.ofNat 64 k
    rw [pc] <;> rfl
  · rw [show 13 = 0 + 1 + 12 by decide, (scan_call_of_pc at_scan).execute h 0, evaluated_execute_zero] <;>
      rfl

variable {D : Finset Query}
variable (sk : SecretKey) (tree : Sample D → MachineState) (mark : Sample D → Mark)
variable (m : Message) (g : D → BitVec 256)

private theorem runAt_scan_resume {x : Sample D} {a k : ℕ} (op : runOpen sub sk x a) :
    runAt sub sk x (a + k) =
      (evalWithAnswerFn (hashOf x) (execute SignerLog.image k (runState sub sk x a))).charge
        (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
  change evalWithAnswerFn (hashOf x) (execute (sub.image .sign) (a + k) (entryOf sub sk x)) = _
  rw [evaluated_execute_split]
  exact if_pos op

theorem scan_execution_of_pc {x : Sample D} {a : ℕ} (op : runOpen sub sk x a)
    (pc : (runState sub sk x a).pc = 0x1238) :
    runOpen sub sk x (a + 13) ∧ runBlocks sub sk x (a + 13) = runBlocks sub sk x a + 1 := by
  have local_exec := (scan_call_of_pc pc).execute (hashOf x) 0
  have full := runAt_scan_resume sk (k := 13) op
  rw [show 13 = 0 + 1 + 12 by decide, local_exec, evaluated_execute_zero] at full
  constructor
  · change (runAt sub sk x (a + 13)).exit = .unfinished
    rw [full] <;> rfl
  · change (runAt sub sk x (a + 13)).compressions = _
    rw [full] <;> rfl

theorem scan_pc_of_open {x : Sample D} {a k : ℕ} (op : runOpen sub sk x a)
    (pc : (runState sub sk x a).pc = 0x1238) (small : k ≤ 13) :
    (runState sub sk x (a + k)).pc = 0x1238 + 4 * BitVec.ofNat 64 k := by
  change (runAt sub sk x (a + k)).state.pc = _
  rw [runAt_scan_resume sk op]
  exact local_scan_pc pc small

theorem live_scan_pc {i : ℕ} {j : Level} (live : liveAt sub sk tree mark i (m, g) = some j)
    {k : ℕ} (small : k ≤ 13) :
    (runState sub sk (m, g) (cutTime sub sk (readyOf sub sk tree mark) i (m, g) + k)).pc =
      0x1238 + 4 * BitVec.ofNat 64 k := by
  let x : Sample D := (m, g)
  have status := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
    (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨_, op, _, ready⟩ := Cuts.cut_ready status
  exact scan_pc_of_open sk op ready.pc small

private theorem scan_offset_nonzero : ∀ k : Fin 14, 0 < k.val →
    (0x1238 : Word) + 4 * BitVec.ofNat 64 k.val ≠ 0x1238 := by decide +kernel

theorem scan_pc_ne_before {x : Sample D} {a n : ℕ} (op : runOpen sub sk x a)
    (pc : (runState sub sk x a).pc = 0x1238) (later : a < n) (near : n ≤ a + 13) :
    (runState sub sk x n).pc ≠ 0x1238 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le later.le
  have hd : d ≤ 13 := by omega
  have hd0 : 0 < d := by omega
  rw [scan_pc_of_open sk op pc hd]
  exact scan_offset_nonzero ⟨d, Nat.lt_succ_of_le hd⟩ hd0

/-- This test can wait for the actual terminal return on a rejecting phase. -/
def installedAbort : Test := fun _ e => e.exit ≠ .unfinished ∨ e.state.pc = 0x1238

theorem quiet_of_reached_stop (abort : Test) (pass : ℕ → Test) {i : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen sub sk (m, g) CYCLE_LIMIT)
    (ready_abort : ∀ n (e : Riscv.Execution), e.state.pc = 0x1238 → abort n e)
    (k : ℕ)
    (past : ∀ p < k, succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      abort pass p g) :
    QuietBefore sk tree mark i j (m, g)
      (endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) abort pass (k + 1) g) := by
  let a := cutTime sub sk (readyOf sub sk tree mark) i (m, g)
  have fit := liveScan_fits_of_terminal sk tree mark m g live terminal
  have scan_eq : (scanTime sk tree mark m i g).val = a + 13 := by
    change min CYCLE_LIMIT (a + 13) = a + 13
    exact min_eq_right fit.le
  intro n after before _ _ ready
  have pc : (runState sub sk (m, g) n).pc = 0x1238 := by
    rcases ready with ⟨_, path⟩ | ⟨_, path⟩ <;> exact path.pc
  change a < n at after
  by_cases early : n ≤ a + 13
  · obtain ⟨d, eq⟩ := Nat.exists_eq_add_of_le after.le
    have hd : d ≤ 13 := by omega
    have hd0 : 0 < d := by omega
    have from_scan := live_scan_pc sk tree mark m g live hd
    change (runState sub sk (m, g) (a + d)).pc = _ at from_scan
    rw [← eq] at from_scan
    exact scan_offset_nonzero ⟨d, Nat.lt_succ_of_le hd⟩ hd0 (from_scan.symm.trans pc)
  · have start : (scanTime sk tree mark m i g).val ≤ n := by rw [scan_eq]; omega
    have no := no_abort_before_stop (fun h n => runAt sub sk (m, h) n)
      (scanTime sk tree mark m i) abort pass g k past start before
    exact no (Or.inr (ready_abort n _ pc))

theorem failed_fee_of_installed_stop (pass : ℕ → Test) {i : ℕ} {j : Level}
    (live : liveAt sub sk tree mark i (m, g) = some j)
    (terminal : ¬ runOpen sub sk (m, g) CYCLE_LIMIT) (k : ℕ)
    (past : ∀ p < k, succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort pass p g)
    (fail : ¬ succeeds (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
      installedAbort pass k g)
    (ready_on_return :
      let t := endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i)
        installedAbort pass (k + 1) g
      runOpen sub sk (m, g) t → (runState sub sk (m, g) t).pc = 0x1238 →
        readyOf sub sk tree mark (m, g) (i + 1) (j.val + 1) (runState sub sk (m, g) t)) :
    FailedFee sk tree mark i j (m, g)
      (endAt (fun h n => runAt sub sk (m, h) n) (scanTime sk tree mark m i) installedAbort pass (k + 1) g) := by
  let exec := fun (h : D → BitVec 256) (n : ℕ) => runAt sub sk (m, h) n
  let scan := scanTime sk tree mark m i
  let t := endAt exec scan installedAbort pass (k + 1) g
  have quiet : QuietBefore sk tree mark i j (m, g) t :=
    quiet_of_reached_stop sk tree mark m g installedAbort pass live terminal
      (fun _ _ pc => Or.inr pc) k past
  have bound : t ≤ CYCLE_LIMIT := endAt_le_limit exec scan installedAbort pass (k + 1) g
  change FailedFee sk tree mark i j (m, g) t
  by_cases limit : t = CYCLE_LIMIT
  · rw [limit]
    exact failedFee_of_limit sk tree mark live (limit ▸ quiet)
  by_cases op : runOpen sub sk (m, g) t
  · have aborted : abortAt installedAbort t (exec g t) := by
      rcases endAt_next_hits exec scan installedAbort pass k g with stop | passed
      · exact stop
      · by_contra clean
        exact fail ⟨passed, clean⟩
    have pc : (runState sub sk (m, g) t).pc = 0x1238 := by
      rcases aborted with at_limit | closed | entry
      · exact (limit at_limit).elim
      · exact (closed op).elim
      · exact entry
    have fit := liveScan_fits_of_terminal sk tree mark m g live terminal
    have scan_eq : (scan g).val = cutTime sub sk (readyOf sub sk tree mark) i (m, g) + 13 :=
      min_eq_right fit.le
    have start : (scan g).val ≤ t :=
      Chain.stageEnd_mono exec (fun h => (scan h).val) (stopAt installedAbort pass) g (Nat.zero_le (k + 1))
    rw [scan_eq] at start
    exact failedFee_of_retry sk tree mark live (by omega) (lt_of_le_of_ne bound limit)
      op quiet (ready_on_return op pc)
  · exact failedFee_of_exit sk tree mark live bound quiet op

#print axioms live_scan_pc
#print axioms scan_execution_of_pc
#print axioms scan_pc_ne_before
#print axioms quiet_of_reached_stop
#print axioms failed_fee_of_installed_stop
end
end Alias29.U2752.LogCap.Price.FreshStageStops
