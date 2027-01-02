import SignLogCapMomentWitness2752
import SignLogHT3LeafReturned2752
import SignLogA5JointReturn2752
import SignLogCapTopBack2752
import SignLogCapTopStatus2752
import SignLogMatchedBlocks
import SignLogTraceReplay2752
import SignLogIndexedBootFrame2752

/-! Ordered calls of the installed signer top run. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Asked (calls)
open SignerLog.HT3Return (LivePath Path topCut top_blocks top_call top_path)
open SignerLog.HT3Clear (returnedPC dualTrace)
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

/-- The stopped top trace with the selected pair and boot span on a hit. -/
theorem top_call_trace_data (sk : SecretKey) (m : Message) (h : Hash) :
    let z := initialState SignerLog.sub .sign (sk, m)
    ∃ (t : MachineState) (n : Nat), n ≤ 4118992405 ∧ t.pc = 0x1010 ∧
      t = (evalWithAnswerFn h (BootProof.topCall sk m)).1 ∧
      calls h (BootProof.topCall sk m) = calls h (topTree sk) ∧
      Path h topCut (Signer.Entry.treeState z) t n (calls h (topTree sk)) ∧
      (evalWithAnswerFn h (topTree sk) = none → t.getReg .x10 = 0) ∧
      (∀ p, evalWithAnswerFn h (topTree sk) = some p →
        t.getReg .x10 ≠ 0 ∧ Signer.Scan.chosenPair t = p ∧ BootSpan z t ∧
          ∃ u k, TracePrefix h topCut (t.setPC 0x1018) u k [SaltWire.seed z]) ∧
      PackedTopBack z t
        (match evalWithAnswerFn h (topTree sk) with
         | some p => Signer.TopTokens.mark p
         | none => fun _ => 0) t := by
  dsimp only
  obtain ⟨L, s, d, front, seek, first, _, _⟩ := Top.Mem.SignerHeap.signer_seek sk m h
  have sim := Top.Mem.SignerHeap.walk_status
    (top_blocks SignerLog.matched_blocks) (top_call SignerLog.top_call_code) seek
  obtain ⟨t, _, n, out, _, _, last⟩ :=
    top_path h SignerLog.code_length sim (fun _ _ _ result _ => result.pc)
  have all := first.trans last
  rw [← Top.Mem.SignerHeap.calls_root h sk] at all
  obtain ⟨p, q⟩ := returnPrefix all.live all.observed all.trace
  have stop : returnedPC t := out.pc
  obtain ⟨_, _, k, _, back, cap, priced, _⟩ := BootProof.pricedReturn sk m h
  have pricedPrefix := (dualTrace priced).2.1
  have actualResult := p.finish (.inl stop) (show d + n ≤ d + n + k by omega)
  have pricedResult := pricedPrefix.finish (.inl back.2.1) (show k ≤ d + n + k by omega)
  have lengthEq : d + n = k := congrArg Prod.snd (actualResult.symm.trans pricedResult)
  have bounded : d + n ≤ 4118992405 := by
    rw [lengthEq]
    exact cap
  have room : d + n ≤ CYCLE_LIMIT := bounded.trans (by decide +kernel)
  have state := congrArg Prod.fst (p.finish (.inl stop) room)
  have queried := q.finish (Steps.refl t) stop room
  refine ⟨t, d+n, bounded, out.pc, state.symm, queried, all,
    fun miss => out.miss (root_none miss), ?_, top_exit_packed sk m h front out⟩
  intro p picked
  obtain ⟨hit, identity, chosen, kept⟩ := out.toExit.success front picked
  obtain ⟨back, span⟩ := BootProof.top_of_front out.pc chosen kept
  obtain ⟨_, _, log, words⟩ := back.hit hit
  obtain ⟨u, k, _, _, trace, _, _⟩ :=
    BootProof.from_choice (input := (sk, m)) h chosen identity log words span
  exact ⟨hit, identity, span, u, k + 3619, trace⟩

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
  obtain ⟨t, n, _, pc, same, callsEq, path, miss, success, packed⟩ := top_call_trace_data sk m h
  refine ⟨t, n, pc, same, callsEq, path, miss, ?_, packed⟩
  intro p picked
  obtain ⟨hit, _, _, seedTrace⟩ := success p picked
  exact ⟨hit, seedTrace⟩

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

#print axioms root_none
#print axioms top_exit_packed
#print axioms keyed_top_packed
#print axioms returnPrefix
#print axioms top_call_trace_data
#print axioms top_call_trace_with_boot
#print axioms top_call_trace
#print axioms topCall_calls_eq
#print axioms keyed_top_state
end Alias29.U2752.LogCap.Price
