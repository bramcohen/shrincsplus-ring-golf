import SignLogCapAssembly2752
import SignLogCapPaidWitness2752
import SignLogCapMomentFreshScanQuiet2752

namespace Alias29.U2752.LogCap.Price.FreshStageStops
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Signer.Scan (Paying reply)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Digest (width)
open Finset Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

variable {D : Finset Query} (sk : SecretKey)
variable (tree : Sample D → MachineState) (mark : Sample D → Mark)

theorem live_scanAt_chosen {i : ℕ} {j : Level} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j) :
    LogCap.ScanAt (entryOf sub sk x) (tree x) (hashOf x) (mark x)
      (fsAt sub sk tree mark i x) i j.val (cutState sub sk tree mark i x) := by
  have status := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
    (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨_, _, fs, at_cut⟩ := Cuts.cut_ready status
  have exists_seed : ∃ fs, LogCap.ScanAt (entryOf sub sk x) (tree x) (seedHash sub sk x) (mark x)
      fs i j.val (cutState sub sk tree mark i x) :=
    ⟨fs, scanAt_congr rfl at_cut⟩
  unfold fsAt
  rw [live]
  simp only [dif_pos exists_seed]
  exact scanAt_congr rfl (Classical.choose_spec exists_seed)

private theorem selected_of_fresh (mk : Mark) (fs : History Place) (a : BitVec 256) {w : Width}
    (fresh : Uniform2752.PhysSelect.kind mk fs a = .fresh w) :
    ∃ p, Uniform2752.GiveUp.Phys.selectPhys mk fs a = some p ∧ width p = w := by
  unfold Uniform2752.PhysSelect.kind at fresh
  cases picked : Uniform2752.Digest.pick mk a with
  | none => rw [picked] at fresh; cases fresh
  | some p =>
    rw [picked] at fresh
    unfold Uniform2752.PhysSelect.kindOf at fresh
    by_cases excluded : Uniform2752.PhysSelect.excluded fs p
    · rw [if_pos excluded] at fresh
      cases fresh
    · rw [if_neg excluded] at fresh
      cases shared : Uniform2752.PhysSelect.stratum fs p with
      | none =>
        rw [shared] at fresh
        injection fresh with hw
        exact ⟨p, by simp [Uniform2752.GiveUp.Phys.selectPhys, picked, Option.filter, excluded], hw⟩
      | some s => rw [shared] at fresh; cases fresh

theorem ordinary_after {x : Sample D} {n k c : ℕ} {t : MachineState}
    (op : runOpen sub sk x n) (path : Steps SignerLog.image (runState sub sk x n) k c t) :
    runOpen sub sk x (n + k) ∧ runState sub sk x (n + k) = t ∧
      runBlocks sub sk x (n + k) = runBlocks sub sk x n := by
  have local_run := path.execute 0
  rw [Nat.zero_add] at local_run
  have full : runAt sub sk x (n + k) =
      (evalWithAnswerFn (hashOf x) (execute SignerLog.image k (runState sub sk x n))).charge
        (runAt sub sk x n).cycles (runAt sub sk x n).compressions := by
    change evalWithAnswerFn (hashOf x) (execute (sub.image .sign) (n + k) (entryOf sub sk x)) = _
    rw [evaluated_execute_split]
    exact if_pos op
  rw [local_run, evalWithAnswerFn_map, evaluated_execute_zero] at full
  refine ⟨?_, ?_, ?_⟩
  · change (runAt sub sk x (n + k)).exit = .unfinished
    rw [full] <;> rfl
  · change (runAt sub sk x (n + k)).state = t
    rw [full] <;> rfl
  · change (runAt sub sk x (n + k)).compressions = (runAt sub sk x n).compressions
    rw [full]
    exact Nat.add_zero _

theorem paid_launch_of_fresh {i : ℕ} {j : Level} {w : Width} {x : Sample D}
    (live : liveAt sub sk tree mark i x = some j) (fresh : physKind sub sk tree mark i x = .fresh w) :
    let a := cutTime sub sk (readyOf sub sk tree mark) i x
    ∃ (payAt requestAt : ℕ) (p : Place) (decoded : MachineState),
      a + 13 ≤ payAt ∧ payAt ≤ requestAt ∧ runOpen sub sk x requestAt ∧
      runBlocks sub sk x requestAt = runBlocks sub sk x (a + 13) ∧ width p = w ∧
      Uniform2752.GiveUp.Phys.selectPhys (mark x) (fsAt sub sk tree mark i x) (scanReply sub sk i x) = some p ∧
      Paying (cutState sub sk tree mark i x) (runState sub sk x payAt) i (scanReply sub sk i x) p ∧
      Steps SignerLog.image (runState sub sk x payAt) 310 424 decoded ∧
      Request LogCap.extra (cutState sub sk tree mark i x) decoded p
        (2^25 - (i+1)) (26 - (j.val+1)) .ht2 (runState sub sk x requestAt) ∧
      LogCap.Tables (runState sub sk x requestAt) := by
  let a := cutTime sub sk (readyOf sub sk tree mark) i x
  let z := cutState sub sk tree mark i x
  let reply_state := reply z (scanReply sub sk i x)
  have ready := live_scanAt_chosen sk tree mark live
  obtain ⟨p, selection, hw⟩ := selected_of_fresh (mark x) (fsAt sub sk tree mark i x) (scanReply sub sk i x) fresh
  obtain ⟨steps, _, pay_state, suffix, _, skipped | ⟨picked, picked_eq, paying⟩⟩ :=
    ready.tail_classified LogCap.installed.back
  · exact False.elim (Option.noConfusion (skipped.1.symm.trans selection))
  have same_place : picked = p := Option.some.inj (picked_eq.symm.trans selection)
  subst picked
  have status := Cuts.segment_status (L := CYCLE_LIMIT) (readyOf sub sk tree mark)
    (runOpen sub sk) (runState sub sk) x i j live
  obtain ⟨_, op, _⟩ := Cuts.cut_ready status
  have split_run : runAt sub sk x (a + 13) =
      (evalWithAnswerFn (hashOf x) (execute SignerLog.image 13 z)).charge
        (runAt sub sk x a).cycles (runAt sub sk x a).compressions := by
    change evalWithAnswerFn (hashOf x) (execute (sub.image .sign) (a + 13) (entryOf sub sk x)) = _
    rw [evaluated_execute_split]
    exact if_pos op
  have scan_exec := (LogCap.call ready).execute (hashOf x) 0
  rw [show 13 = 0 + 1 + 12 by decide, scan_exec, evaluated_execute_zero] at split_run
  have scan_open : runOpen sub sk x (a + 13) := by
    change (runAt sub sk x (a + 13)).exit = .unfinished
    rw [split_run] <;> rfl
  have scan_state : runState sub sk x (a + 13) = reply_state := by
    change (runAt sub sk x (a + 13)).state = reply_state
    rw [split_run] <;> rfl
  let payAt := a + 13 + steps
  have pay_path : Steps SignerLog.image (runState sub sk x (a + 13)) steps _ pay_state := by
    rw [scan_state]
    exact suffix
  obtain ⟨pay_open, paid_state, paid_fee⟩ := ordinary_after sk scan_open pay_path
  obtain ⟨decoded, request, n, _, decode, launch, _, req, tab⟩ :=
    LogCap.launch_with_decode (sk, x.1) rfl ready selection paying
  have req_path : Steps SignerLog.image (runState sub sk x payAt) (310 + n) _ request := by
    rw [paid_state]
    exact decode.trans launch
  obtain ⟨req_open, req_state, req_fee⟩ := ordinary_after sk pay_open req_path
  refine ⟨payAt, payAt + (310 + n), p, decoded, Nat.le_add_right _ _, Nat.le_add_right _ _,
    req_open, req_fee.trans paid_fee, hw, selection, ?_, ?_, ?_, ?_⟩
  · rw [paid_state]
    exact paying
  · rw [paid_state]
    exact decode
  · rw [req_state]
    exact req
  · rw [req_state]
    exact tab

#print axioms live_scanAt_chosen
#print axioms ordinary_after
#print axioms paid_launch_of_fresh
end
end Alias29.U2752.LogCap.Price.FreshStageStops
