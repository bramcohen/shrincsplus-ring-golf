import SignLogCapMomentWitness2752
import SignLogHT3LeafEntry2752
import SignLogCapTopBack2752
import SignLogCapTopStatus2752
import SignLogMatchedBlocks
import SignLogTraceReplay2752
import SignLogBootTop2752
import SignLogCapEntry2752
import SignLogCapMomentReach2752
import SignLogIndexedBootFrame2752

/-! Ordered calls of the installed signer top run and the initial setup fee.
See docs/reduction/SignLogSetupCut2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls)
open SignerLog.HT3Return (LivePath Path topCut top_blocks top_call top_path)
open SignerLog.HT3Clear (returnedPC)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix observe)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

private theorem returnPrefix {h : Hash} {cut : MachineState → Prop}
    {s t : MachineState} {n : Nat} {qs : List Query}
    (live : LivePath SignerLog.image h s t n)
    (pref : Prefix SignerLog.image h cut s t n)
    (trace : TracePrefix h cut s t n qs) :
    Prefix SignerLog.image h returnedPC s t n ∧
      TracePrefix h returnedPC s t n qs := by
  induction live generalizing qs with
  | refl =>
    rw [trace.zero]
    exact ⟨.refl, .refl⟩
  | step go op run _ ih =>
    have off := pref.split.1
    have tail := (TracePrefix.ordinary (h := h) off op run).cancel trace
    obtain ⟨p, q⟩ := ih ((Prefix.ordinary off op run).cancel pref) tail.2
    rw [tail.1]
    exact ⟨by simpa only [Nat.add_comm 1] using (Prefix.ordinary go op run).trans p,
      by simpa only [Nat.add_comm 1] using (TracePrefix.ordinary go op run).trans q⟩
  | hash go op mode valid _ ih =>
    have off := pref.split.1
    have tail := (TracePrefix.hash (h := h) off op mode valid).cancel trace
    obtain ⟨p, q⟩ := ih ((Prefix.hash off op mode valid).cancel pref) tail.2
    rw [tail.1]
    exact ⟨by simpa only [Nat.add_comm 1] using (Prefix.hash go op mode valid).trans p,
      by simpa only [Nat.add_comm 1] using (TracePrefix.hash go op mode valid).trans q⟩

private theorem walk_fuel :
    31226211 + Top.Mem.SignerHeap.walkBudget ≤ CYCLE_LIMIT := by
  decide +kernel

private theorem root_none {sk : SecretKey} {h : Hash}
    (miss : evalWithAnswerFn h (topTree sk) = none) :
    evalWithAnswerFn h (Top.fullPass (Top.Mem.SignerHeap.inputLeaves h sk)) = none := by
  unfold topTree Top.root at miss
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_map] at miss
  change Option.map Top.scanFull.pair
    (evalWithAnswerFn h (Top.fullPass (Top.Mem.SignerHeap.inputLeaves h sk))) = none at miss
  cases got : evalWithAnswerFn h (Top.fullPass (Top.Mem.SignerHeap.inputLeaves h sk)) with
  | none => rfl
  | some a => rw [got] at miss; cases miss

private theorem top_exit_packed (sk : SecretKey) (m : Message) (h : Hash)
    {L t : MachineState}
    (front : Top.Mem.SignerHeap.Front (tailEntry sk m) L)
    (out : Top.Mem.SignerHeap.Status L t
      (evalWithAnswerFn h (Top.fullPass (Top.Mem.SignerHeap.inputLeaves h sk)))) :
    PackedTopBack (tailEntry sk m) t
      (match evalWithAnswerFn h (topTree sk) with
       | some p => Signer.TopTokens.mark p
       | none => fun _ => 0) t := by
  cases e : evalWithAnswerFn h (topTree sk) with
  | none =>
    have zero := out.miss (root_none e)
    exact ⟨top_zero out.pc zero, fun hit => (hit zero).elim⟩
  | some p =>
    obtain ⟨_, same, chosen, kept⟩ := out.toExit.success front e
    obtain ⟨back, span⟩ := BootProof.top_of_front out.pc chosen kept
    exact BootProof.packed_of_top_back back (fun _ => ⟨same, e, span⟩)

/-- The stopped signer path retains every top-tree query in order, including on a miss. -/
theorem top_call_trace_with_boot (sk : SecretKey) (m : Message) (h : Hash) :
    let z := initialState SignerLog.sub .sign (sk, m)
    ∃ (t : MachineState) (n : Nat), t.pc = 0x1010 ∧
      t = (evalWithAnswerFn h (BootProof.topCall sk m)).1 ∧
      calls h (BootProof.topCall sk m) = calls h (topTree sk) ∧
      Path h topCut (Signer.Entry.treeState z) t n (calls h (topTree sk)) ∧
      (evalWithAnswerFn h (topTree sk) = none → t.getReg .x10 = 0) ∧
      (∀ p, evalWithAnswerFn h (topTree sk) = some p →
        t.getReg .x10 ≠ 0 ∧
          ∃ u k, TracePrefix h topCut (t.setPC 0x1018) u k [SaltWire.seed z]) ∧
      PackedTopBack z t
        (match evalWithAnswerFn h (topTree sk) with
         | some p => Signer.TopTokens.mark p
         | none => fun _ => 0) t := by
  dsimp only
  obtain ⟨L, s, d, front, seek, first, hd, _⟩ := Top.Mem.SignerHeap.signer_seek sk m h
  have sim := Top.Mem.SignerHeap.walk_status
    (top_blocks SignerLog.matched_blocks) (top_call SignerLog.top_call_code) seek
  obtain ⟨t, _, n, out, _, hn, last⟩ :=
    top_path h SignerLog.code_length sim (fun _ _ _ result _ => result.pc)
  have all := first.trans last
  rw [← Top.Mem.SignerHeap.calls_root h sk] at all
  have room := (Nat.add_le_add hd hn).trans walk_fuel
  obtain ⟨p, q⟩ := returnPrefix all.live all.observed all.trace
  have stop : returnedPC t := out.pc
  have state := congrArg Prod.fst (p.finish (.inl stop) room)
  have queried := q.finish (Steps.refl t) stop room
  refine ⟨t, d+n, out.pc, state.symm, queried, all,
    fun miss => out.miss (root_none miss), ?_, top_exit_packed sk m h front out⟩
  intro p picked
  obtain ⟨hit, identity, chosen, kept⟩ := out.toExit.success front picked
  obtain ⟨back, span⟩ := BootProof.top_of_front out.pc chosen kept
  obtain ⟨_, _, log, words⟩ := back.hit hit
  obtain ⟨u, k, _, _, trace, _, _⟩ :=
    BootProof.from_choice (input := (sk, m)) h chosen identity log words span
  exact ⟨hit, u, k + 3619, trace⟩

theorem top_call_trace (sk : SecretKey) (m : Message) (h : Hash) :
    let z := initialState SignerLog.sub .sign (sk, m)
    ∃ (t : MachineState) (n : Nat), t.pc = 0x1010 ∧
      t = (evalWithAnswerFn h (BootProof.topCall sk m)).1 ∧
      calls h (BootProof.topCall sk m) = calls h (topTree sk) ∧
      Path h topCut (Signer.Entry.treeState z) t n (calls h (topTree sk)) ∧
      PackedTopBack z t
        (match evalWithAnswerFn h (topTree sk) with
         | some p => Signer.TopTokens.mark p
         | none => fun _ => 0) t := by
  obtain ⟨t, n, pc, same, queried, path, _, _, packed⟩ := top_call_trace_with_boot sk m h
  exact ⟨t, n, pc, same, queried, path, packed⟩

theorem topCall_calls_eq (sk : SecretKey) (m : Message) (h : Hash) :
    calls h (BootProof.topCall sk m) = calls h (topTree sk) := by
  obtain ⟨_, _, _, _, eq, _⟩ := top_call_trace sk m h
  exact eq

theorem keyed_top_state (sk : SecretKey) {D : Finset Query} (x : Sample D) :
    treeK sk x = (evalWithAnswerFn (hashOf x) (BootProof.topCall sk x.1)).1 := by
  apply treeK_eq
  intro q hq
  rw [topCall_calls_eq] at hq
  exact hq

theorem keyed_top_packed (sk : SecretKey) {D : Finset Query} (x : Sample D) :
    let z := initialState SignerLog.sub .sign (sk, x.1)
    ∃ n : Nat, LivePath SignerLog.image (hashOf x) (Signer.Entry.treeState z) (treeK sk x) n ∧
      PackedTopBack z (treeK sk x) (markK sk x) (treeK sk x) := by
  dsimp only
  obtain ⟨t, n, _, same, _, path, packed⟩ := top_call_trace sk x.1 (hashOf x)
  have eq : t = treeK sk x := same.trans (keyed_top_state sk x).symm
  rw [← eq, markK_eq]
  exact ⟨n, path.live, packed⟩

private theorem counted_prefix {h : Hash} {cut post : MachineState → Prop}
    {s t : MachineState} {n : ℕ} (live : LivePath SignerLog.image h s t n) :
    ∀ {qs : List Query}, Prefix SignerLog.image h cut s t n →
      TracePrefix h cut s t n qs → ∀ {b o : ℕ},
      FixedSegment SignerLog.image h post t b o →
      ∃ overhead, FixedSegment SignerLog.image h post s (listBlocks qs + b) overhead := by
  induction live with
  | refl =>
    intro qs _ trace b o tail
    exact ⟨o, by simpa only [trace.zero, listBlocks_nil, Nat.zero_add] using tail⟩
  | step _ op run _ ih =>
    intro qs pref trace b o tail
    have p := Prefix.ordinary (h := h) pref.split.1 op run
    have q := TracePrefix.ordinary (h := h) pref.split.1 op run
    obtain ⟨eq, rest⟩ := q.cancel trace
    obtain ⟨_, next⟩ := ih (p.cancel pref) rest tail
    rw [eq, List.nil_append]
    exact ⟨_, FixedSegment.steps (.step op run (.refl _)) next⟩
  | hash _ op mode valid _ ih =>
    intro qs pref trace b o tail
    have p := Prefix.hash (h := h) pref.split.1 op mode valid
    have q := TracePrefix.hash (h := h) pref.split.1 op mode valid
    obtain ⟨eq, rest⟩ := q.cancel trace
    obtain ⟨_, next⟩ := ih (p.cancel pref) rest tail
    simp only [eq, List.cons_append, List.nil_append, listBlocks_cons, Nat.add_assoc]
    exact ⟨_, FixedSegment.hash op mode valid next⟩

private theorem counted_setup (sk : SecretKey) {D : Finset Query} (x : Sample D) :
    ∃ overhead, FixedSegment SignerLog.image (hashOf x)
      (readyOf SignerLog.sub sk (treeK sk) (markK sk) x 0 0)
      (entryOf SignerLog.sub sk x) (treeCost KeygenTie.plan sk x + 1) overhead := by
  obtain ⟨t, _, _, same, _, path, packed⟩ := top_call_trace sk x.1 (hashOf x)
  have eq : t = treeK sk x := same.trans (keyed_top_state sk x).symm
  let z := entryOf SignerLog.sub sk x
  have start : Steps SignerLog.image z 4 4 (Signer.Entry.treeState z) :=
    (SignerLog.Scan.TargetStages.enter_top sk x.1).1
  obtain ⟨_, run⟩ := counted_prefix path.live path.observed path.trace
    (LogCap.top_exit (hashOf x) packed)
  unfold readyOf
  rw [← eq, markK_eq, treeCost, KeygenTie.model,
    ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map, compBlocks_eq_listBlocks]
  exact ⟨_, FixedSegment.steps start run⟩

private theorem fee0_le_total {D : Finset Query} (signer : Submission) (sk : SecretKey)
    (ready : Sample D → ℕ → ℕ → MachineState → Prop) (x : Sample D) :
    fee0 signer sk ready x ≤ runBlocks signer sk x CYCLE_LIMIT := by
  unfold fee0 Cuts.cut
  split
  · exact le_rfl
  · rename_i live
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp live
    exact runBlocks_mono signer sk x (Nat.le_of_lt (Cuts.cut_ready hj).1)

private theorem initial_fee_le {D : Finset Query} (signer : Submission) (sk : SecretKey)
    (ready : Sample D → ℕ → ℕ → MachineState → Prop) (x : Sample D) {n b : ℕ}
    (bound : runBlocks signer sk x n ≤ b)
    (reached : (runOpen signer sk x n ∧ ready x 0 0 (runState signer sk x n)) ∨
      ¬ runOpen signer sk x n) :
    fee0 signer sk ready x ≤ b := by
  by_cases fuel : CYCLE_LIMIT ≤ n
  · exact (fee0_le_total signer sk ready x).trans
      ((runBlocks_mono signer sk x fuel).trans bound)
  · have hn : n < CYCLE_LIMIT := Nat.lt_of_not_ge fuel
    rcases reached with ⟨openRun, atReady⟩ | stopped
    · have witness : ∃ k, k < CYCLE_LIMIT ∧ runOpen signer sk x k ∧
          ready x 0 0 (runState signer sk x k) := ⟨n, hn, openRun, atReady⟩
      have initial : Cuts.status (ready x) (runOpen signer sk x) (runState signer sk x)
          CYCLE_LIMIT 0 = some 0 := by
        simp only [Cuts.status, Cuts.cutAt, dif_pos witness] <;> rfl
      have earliest : Cuts.time (ready x) (runOpen signer sk x) (runState signer sk x)
          CYCLE_LIMIT 0 ≤ n := by
        unfold Cuts.time Cuts.cutAt
        rw [dif_pos witness]
        exact Nat.find_min' witness ⟨hn, openRun, atReady⟩
      simpa only [fee0, Cuts.cut, initial, Option.some_ne_none, if_false] using
        (runBlocks_mono signer sk x earliest).trans bound
    · have splitFuel : CYCLE_LIMIT = n + (CYCLE_LIMIT - n) := by omega
      have total : runBlocks signer sk x CYCLE_LIMIT = runBlocks signer sk x n := by
        unfold runBlocks runAt
        rw [splitFuel, evaluated_execute_split, resume_of_ne _ _ stopped]
      exact (fee0_le_total signer sk ready x).trans (total.trans_le bound)

/-- Setup on the keyed signing trace, for any choice of the inner quotation. -/
theorem keyed_setup_trace (sk : SecretKey) {D : Finset Query}
    (inner : ℕ → Level → Fin 3 → ℝ) :
    SetupTrace SignerLog.sub sk KeygenTie.plan
      (sampleTrace (D := D) SignerLog.sub sk (treeK sk) (markK sk) inner) where
  setup x := by
    obtain ⟨_, run⟩ := counted_setup sk x
    obtain ⟨_, bound, reached⟩ := run.reach
    exact initial_fee_le SignerLog.sub sk (readyOf SignerLog.sub sk (treeK sk) (markK sk))
      x bound reached
  initial x := by
    let ready := readyOf SignerLog.sub sk (treeK sk) (markK sk)
    change live0 SignerLog.sub sk ready x = none ∨ live0 SignerLog.sub sk ready x = some 0
    by_cases first : ∃ n, n < CYCLE_LIMIT ∧ runOpen SignerLog.sub sk x n ∧
        ready x 0 0 (runState SignerLog.sub sk x n)
    · right
      simp only [live0, Cuts.status, Cuts.cutAt, dif_pos first] <;> rfl
    · left
      simp only [live0, Cuts.status, Cuts.cutAt, dif_neg first]
  terminal := terminal_of_guard _ (trace_guard SignerLog.sub sk
    (readyOf SignerLog.sub sk (treeK sk) (markK sk)))
  dominates := dominates_7_8_3_5 SignerLog.sub sk (readyOf SignerLog.sub sk (treeK sk) (markK sk))

#print axioms root_none
#print axioms top_exit_packed
#print axioms keyed_top_packed
#print axioms returnPrefix
#print axioms walk_fuel
#print axioms top_call_trace_with_boot
#print axioms top_call_trace
#print axioms topCall_calls_eq
#print axioms keyed_top_state
#print axioms keyed_setup_trace
end Alias29.U2752.LogCap.Price
