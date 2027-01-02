import SignLogCapMomentPaidHTBodyTrace2752
import SignLogCapMomentPaidNoReady2752
import SignLogCapInstalled2752

/-! The exact last-level HT miss prefix through the physical rejection entry.
See docs/reduction/SharedPaidLastHTMiss2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open SignerLog.Refusal (Row)
open SignerLog.Scan (Both SavedFor failedStage)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.Asked (calls)
open Price (TimedCalls)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

/-- An exhausted paid count takes the ordinary miss path straight to rejection. -/
theorem Back.last_miss_steps {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i : ℕ} {p : Place} {r : Row}
    (d : Back entry tree h mark fs i 14 p r s) (w : Windows image)
    (miss : s.getReg .x10 = 0 ∨ s.getReg .x10 = 4) :
    ∃ u n c, Steps image s n c u ∧ u.pc = 0x136c := by
  rcases miss with zero | four
  · obtain ⟨t,run,pc,sp,mem⟩ := caller_zero r s d.pc zero
    have save : SavedFor t p (failedStage r) := by
      have a := d.saved
      cases r <;> simp only [failedStage,SavedFor,mem] <;> exact a
    have point : t.pc = SignerLog.Scan.failurePC (failedStage r) :=
      pc.trans (by cases r <;> rfl)
    obtain ⟨_,_,u,write,atSlot,stack,_,keep⟩ := SignerLog.Scan.write ⟨point,save⟩
      (sp.trans d.base) (d.both.frame fun q _ => mem q) (by rw [d.len]; decide)
    have paid : (u.getMem 0x18d8).toNat = 15 := by
      rw [keep _ (fun hbad => absurd (history_band hbad) (by decide)), mem]
      exact d.paid
    have rejectPC : (retryTarget u).pc = 0x136c := by
      change (if (u.getMem 0x18d8).toNat < 15 then 0x145c else 0x136c) = _
      rw [paid] <;> rfl
    exact ⟨_,_,_,(run.trans write).trans (slot_steps w.slots atSlot stack),rejectPC⟩
  · obtain ⟨t,run,pc,_,_⟩ := caller_four r s d.pc four
    exact ⟨t,_,_,run,pc⟩

/-- A final-level miss keeps the scan-free HT body trace all the way to rejection. -/
theorem final_ht_miss_to_reject {entry tree old decoded s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i : ℕ} {p : Place} {l : Layer}
    (scan : ScanAt entry tree h mark fs i 14 old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(14+1)) l s)
    (tabs : Tables s) (lower : l = .ht0 ∨ l = .ht1) :
    ∃ (t : MachineState) (qs : List Query), Report extra p l s t ∧
      (∀ q ∈ qs, q ∉ Set.range (message entry)) ∧
      ((t.getReg .x10 = 0 ∨ t.getReg .x10 = 4) →
        ∃ u, u.pc = 0x136c ∧ TimedCalls h image s u qs) := by
  obtain ⟨t,first,rest,report,keep,_,path,_,off⟩ := ht_report_off_message req tabs h lower entry
  refine ⟨t,first ++ rest,report,off,?_⟩
  intro miss
  have back := lower_back scan req report (keep.counts tabs)
  obtain ⟨u,_,_,steps,pc⟩ := back.last_miss_steps installed miss
  exact ⟨u,pc,by simpa only [List.append_nil] using path.trans (Price.TimedCalls.of_steps steps)⟩

/-- A scan-free timed prefix to rejection excludes unfinished Ready at any later fuel. -/
theorem no_ready_after_paid_reject {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a r i j : ℕ} {u : MachineState} {qs : List Query}
    (oa : Price.runOpen sub sk x a) (ar : a ≤ r) (op : Price.runOpen sub sk x r)
    (pc : u.pc = 0x136c) (path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) u qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message (Price.entryOf sub sk x))) :
    ¬ Price.readyOf sub sk tree mark x i j (Price.runState sub sk x r) := by
  obtain ⟨n,live,state,seen⟩ := Price.timed_calls_after sk x oa path
  have rejectPC : (Price.runState sub sk x (a+n)).pc = 0x136c := by
    rw [state]
    exact pc
  by_cases before : r ≤ a + n
  · refine Price.no_ready_on_paid_interval sk tree mark oa ar before (.inr rejectPC) ?_ op
    intro q mem
    rw [show a+n-a = n by omega, seen] at mem
    exact off q mem
  · intro ready
    obtain ⟨same,one⟩ := Price.ready_clock sk tree mark op ready
    have a12 := Price.runBlocks_eq_at_reject sk x live rejectPC (n := r+12) (by omega)
    have a13 := Price.runBlocks_eq_at_reject sk x live rejectPC (n := r+13) (by omega)
    omega

private theorem execute_restart_terminal (im : Image) (h : Hash) (n : ℕ) :
    ∀ (s : MachineState) (fuel : ℕ),
      (evalWithAnswerFn h (execute im n s)).exit ≠ .unfinished →
      (evalWithAnswerFn h (execute im (fuel+1) (evalWithAnswerFn h (execute im n s)).state)).exit ≠
        .unfinished := by
  induction n with
  | zero =>
    intro s _ closed
    rw [evaluated_execute_zero] at closed
    exact (closed rfl).elim
  | succ n ih =>
    intro s fuel closed
    rcases fetched : fetch im s with _ | inst
    · rw [evaluated_fetch_none h n fetched, evaluated_fetch_none h fuel fetched]
      decide
    by_cases ecall : inst = .base .ECALL
    · subst inst
      by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · rw [evaluated_hash_step h n fetched valid.1 valid.2, Execution.charge_exit] at closed
        rw [evaluated_hash_step h n fetched valid.1 valid.2, Execution.charge_state]
        exact ih _ fuel closed
      by_cases halt : s.getReg .x5 = 1#64
      · rw [evaluated_halt h n fetched halt] at closed ⊢
        rw [evaluated_halt h fuel fetched halt]
        exact closed
      by_cases mode : s.getReg .x5 = 0
      · have invalid : hashArgumentsValid s = false := by
          cases check : hashArgumentsValid s
          · rfl
          · exact (valid ⟨mode,check⟩).elim
        rw [evaluated_ecall_rejected h n fetched mode invalid,
          evaluated_ecall_rejected h fuel fetched mode invalid]
        decide
      · rw [evaluated_ecall_unsupported h n fetched mode halt,
          evaluated_ecall_unsupported h fuel fetched mode halt]
        decide
    · rcases stepped : ordinaryStep s inst with _ | t
      · rw [evaluated_ordinary_none h n fetched ecall stepped,
          evaluated_ordinary_none h fuel fetched ecall stepped]
        decide
      · rw [evaluated_ordinary_step h n fetched stepped, Execution.charge_exit] at closed
        rw [evaluated_ordinary_step h n fetched stepped, Execution.charge_state]
        exact ih t fuel closed

/-- A Ready machine state is impossible at a closed global run. -/
theorem ready_run_open {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {r i j : ℕ} (ready : Price.readyOf sub sk tree mark x i j (Price.runState sub sk x r)) :
    Price.runOpen sub sk x r := by
  by_contra closed
  have stopped := execute_restart_terminal image (Price.hashOf x) r (Price.entryOf sub sk x) 12 closed
  obtain ⟨_,atScan⟩ := ready
  have scan := LogCap.call atScan
  change (evalWithAnswerFn (Price.hashOf x) (execute image (12+1) (Price.runState sub sk x r))).exit ≠
    .unfinished at stopped
  rw [show 12+1 = 0+1+12 by decide, scan.execute (Price.hashOf x) 0] at stopped
  exact stopped rfl

/-- The timed rejection prefix excludes Ready even after the global run has exited. -/
theorem no_ready_after_paid_reject_any {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a r i j : ℕ} {u : MachineState} {qs : List Query}
    (oa : Price.runOpen sub sk x a) (ar : a ≤ r)
    (pc : u.pc = 0x136c) (path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) u qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message (Price.entryOf sub sk x))) :
    ¬ Price.readyOf sub sk tree mark x i j (Price.runState sub sk x r) := by
  intro ready
  exact no_ready_after_paid_reject sk tree mark oa ar (ready_run_open sk tree mark ready) pc path off ready

#print axioms Back.last_miss_steps
#print axioms final_ht_miss_to_reject
#print axioms no_ready_after_paid_reject
#print axioms ready_run_open
#print axioms no_ready_after_paid_reject_any

end Alias29.U2752.LogCap
