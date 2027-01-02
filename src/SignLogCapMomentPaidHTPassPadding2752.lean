import SignLogCapMomentPaidScanOverlap2752
import SignLogRingWalk2752

/-! The scan-free padding at the concrete following state of an HT pass.
See docs/reduction/SharedPaidHTPassPadding2752.md. -/

namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open Alias29.Contest.SaltWire (message)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image sub)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Report Following Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.Asked (calls calls_pure)
open Price (TimedCalls calls_map calls_query_bind)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem execute_calls_le_steps (im : Image) (h : Hash) (n : ℕ) :
    ∀ s : MachineState, (calls h (execute im n s)).length ≤ n := by
  induction n with
  | zero => intro _; exact le_rfl
  | succ n ih =>
    intro s
    rcases fetched : fetch im s with _ | inst
    · simp [execute, fetched]
    by_cases ecall : inst = .base .ECALL
    · subst inst
      by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · rw [execute_hash n fetched valid.1 valid.2, calls_query_bind, calls_map, List.length_cons]
        exact Nat.succ_le_succ (ih _)
      by_cases halt : s.getReg .x5 = 1#64
      · rw [execute_halt n fetched halt, calls_pure]
        exact Nat.zero_le _
      by_cases mode : s.getReg .x5 = 0#64
      · have invalid : hashArgumentsValid s = false := by
          cases check : hashArgumentsValid s
          · rfl
          · exact (valid ⟨mode,check⟩).elim
        simp [execute, fetched, mode, invalid, halt]
      · simp [execute, fetched, mode, halt]
    · rcases stepped : ordinaryStep s inst with _ | t
      · cases inst with
        | base j => cases j <;> first | exact absurd rfl ecall | simp_all [execute]
        | word op rd rs1 rs2 => simp [execute, fetched, stepped]
        | sraiw rd rs sh => simp [execute, fetched, stepped]
      · rw [execute_ordinary n fetched stepped, calls_map]
        exact (ih t).trans (Nat.le_succ _)

theorem ht_builder_live_padding {old decoded s : MachineState} {p : Place} {l : Layer} {n k : ℕ}
    (next : Request extra old decoded p n k l s) (h : Hash) (entry : MachineState) :
    ∃ fuel ≥ 13, (evalWithAnswerFn h (execute image fuel s)).exit = .unfinished ∧
      ∀ q ∈ calls h (execute image fuel s), q ∉ Set.range (message entry) := by
  obtain ⟨_,_,qs,_,_,_,trace,len,allow⟩ := built_with_counted_permissions next h
  obtain ⟨fuel,opened,splits⟩ := trace
  have actual := splits 0
  rw [Nat.zero_add] at actual
  change _ = qs ++ [] at actual
  rw [List.append_nil] at actual
  have enough := execute_calls_le_steps image h fuel s
  rw [actual,len] at enough
  have minimum : 13 ≤ LowerLeaf.All.blocks l := by cases l <;> decide
  refine ⟨fuel,minimum.trans enough,opened.1,?_⟩
  intro q mem
  rw [actual] at mem
  exact permitted_off_message (allow (.leaf p) q mem) entry

theorem ht_builder_padding {old decoded s : MachineState} {p : Place} {l : Layer} {n k : ℕ}
    (next : Request extra old decoded p n k l s) (h : Hash) (entry : MachineState) :
    ∃ fuel ≥ 13, ∀ q ∈ calls h (execute image fuel s), q ∉ Set.range (message entry) := by
  obtain ⟨fuel,minimum,_,off⟩ := ht_builder_live_padding next h entry
  exact ⟨fuel,minimum,off⟩

/-- Every physical following state has at least thirteen scan-free instructions and stays open. -/
theorem ht_handoff_live_padding {old decoded s : MachineState} {p : Place} {l : Layer} {n k : ℕ}
    (next : Following extra old decoded p n k l s)
    (h : Hash) (entry : MachineState) :
    ∃ fuel ≥ 13, (evalWithAnswerFn h (execute image fuel s)).exit = .unfinished ∧
      ∀ q ∈ calls h (execute image fuel s), q ∉ Set.range (message entry) := by
  cases l with
  | ht0 =>
    change Ring extra old decoded p n k s at next
    obtain ⟨_,fuel,metadataRun,lo⟩ := SignerLog.Scan.TargetStages.metadata_run_with_floor next.pc h
    have empty : calls h (execute image fuel s) = [] := by
      have run := metadataRun.steps.execute 0
      rw [Nat.zero_add] at run
      rw [run, calls_map] <;> rfl
    have opened : (evalWithAnswerFn h (execute image fuel s)).exit = .unfinished := by
      have native := metadataRun.steps.execute 0
      rw [Nat.zero_add] at native
      rw [native,evalWithAnswerFn_map,evaluated_execute_zero]
      rfl
    refine ⟨fuel,by omega,opened,?_⟩
    intro q mem
    rw [empty] at mem
    cases mem
  | ht1 => exact ht_builder_live_padding (l := .ht0) next h entry
  | ht2 => exact ht_builder_live_padding (l := .ht1) next h entry

theorem ht_handoff_padding {old decoded s : MachineState} {p : Place} {l : Layer} {n k : ℕ}
    (next : Following extra old decoded p n k l s)
    (h : Hash) (entry : MachineState) :
    ∃ fuel ≥ 13, ∀ q ∈ calls h (execute image fuel s), q ∉ Set.range (message entry) := by
  obtain ⟨fuel,minimum,_,off⟩ := ht_handoff_live_padding next h entry
  exact ⟨fuel,minimum,off⟩

/-- A padded handoff excludes a Ready whose query would fall in its trace,
including preparation that overlaps its start. -/
theorem no_ready_through_overlapping_handoff {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a : ℕ} {u : MachineState} {qs : List Query} (live : Price.runOpen sub sk x a)
    (path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) u qs)
    (off : ∀ q ∈ qs, q ∉ Set.range (message (Price.entryOf sub sk x)))
    (padding : ∃ k ≥ 13, ∀ q ∈ calls (Price.hashOf x) (execute image k u),
      q ∉ Set.range (message (Price.entryOf sub sk x))) :
    ∃ b, a ≤ b ∧ Price.runOpen sub sk x b ∧ Price.runState sub sk x b = u ∧
      ∀ r i j, a ≤ r + 12 → r ≤ b → ¬ Price.readyOf sub sk tree mark x i j (Price.runState sub sk x r) := by
  obtain ⟨n,⟨openEnd,endState⟩,requests⟩ := path
  obtain ⟨k,klo,pad_off⟩ := padding
  have eq : Price.runAt sub sk x (a+n) =
      (evalWithAnswerFn (Price.hashOf x) (execute image n (Price.runState sub sk x a))).charge
        (Price.runAt sub sk x a).cycles (Price.runAt sub sk x a).compressions := by
    unfold Price.runAt
    rw [evaluated_execute_split]
    exact if_pos live
  have ob : Price.runOpen sub sk x (a+n) := by
    change (Price.runAt sub sk x (a+n)).exit = .unfinished
    rw [eq]
    exact openEnd
  have sb : Price.runState sub sk x (a+n) = u := by
    change (Price.runAt sub sk x (a+n)).state = u
    rw [eq]
    exact endState
  refine ⟨a+n,Nat.le_add_right _ _,ob,sb,?_⟩
  intro r i j ar rb
  refine Price.no_ready_overlapping_scan_free_prefix sk tree mark (u := a+n+k) live ar
    (by omega) ?_
  intro q mem
  change q ∈ calls (Price.hashOf x) (execute image (a+n+k-a) (Price.runState sub sk x a)) at mem
  rw [show a+n+k-a = k+n by omega, requests k, List.mem_append] at mem
  exact mem.elim (off q) (pad_off q)

/-- From an actual last-level HT request, there is a physical stopping candidate
through which an unchanged Ready is impossible. -/
theorem last_ht_request_stop_window {D : Finset Query} (sk : SecretKey)
    (tree : Price.Sample D → MachineState) (mark : Price.Sample D → Mark) {x : Price.Sample D}
    {a i : ℕ} {l : Layer} {old decoded : MachineState} {p : Place} {fs : History Place}
    (live : Price.runOpen sub sk x a)
    (scan : ScanAt (Price.entryOf sub sk x) (tree x) (Price.hashOf x) (mark x) fs i 14 old)
    (req : Request extra old decoded p (2^25-(i+1)) (26-(14+1)) l (Price.runState sub sk x a))
    (tabs : Tables (Price.runState sub sk x a)) :
    ∃ b, a ≤ b ∧ Price.runOpen sub sk x b ∧
      ((Following extra old decoded p (2^25-(i+1)) (26-(14+1)) l (Price.runState sub sk x b) ∧
        Tables (Price.runState sub sk x b)) ∨ (Price.runState sub sk x b).pc = 0x136c) ∧
      ∀ r, a ≤ r → r ≤ b → ¬ Price.readyOf sub sk tree mark x (i+1) 14 (Price.runState sub sk x r) := by
  obtain ⟨t,qs,report,atReport,trace,off,handoff⟩ :=
    ht_handoff_off_message req tabs (Price.hashOf x) (Price.entryOf sub sk x)
  rcases report.tag with hit | miss
  · obtain ⟨u,next,tables,path,_⟩ := handoff hit
    have pad := ht_handoff_padding next (Price.hashOf x) (Price.entryOf sub sk x)
    obtain ⟨b,ab,openEnd,state,quiet⟩ := no_ready_through_overlapping_handoff sk tree mark live path off pad
    refine ⟨b,ab,openEnd,.inl ?_,fun r lo hi => quiet r (i+1) 14 (by omega) hi⟩
    rw [state]
    exact ⟨next,tables⟩
  · have back := lower_back scan req report atReport
    obtain ⟨u,_,_,steps,pc⟩ := back.last_miss_steps installed miss
    have path : TimedCalls (Price.hashOf x) image (Price.runState sub sk x a) u qs := by
      simpa only [List.append_nil] using trace.trans (Price.TimedCalls.of_steps steps)
    obtain ⟨n,openEnd,state,_⟩ := Price.timed_calls_after sk x live path
    refine ⟨a+n,Nat.le_add_right _ _,openEnd,.inr ?_,fun r lo _ =>
      no_ready_after_paid_reject_any sk tree mark live lo pc path off⟩
    rw [state]
    exact pc

#print axioms ht_handoff_live_padding
#print axioms ht_handoff_padding
#print axioms no_ready_through_overlapping_handoff
#print axioms last_ht_request_stop_window

end Alias29.U2752.LogCap
