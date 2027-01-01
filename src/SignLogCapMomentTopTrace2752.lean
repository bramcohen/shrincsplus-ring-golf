import SignLogCapMomentWitness2752
import SignLogHT3LeafEntry2752
import SignLogMatchedBlocks
import SignLogTraceReplay2752

/-! Ordered calls of the installed signer top run. -/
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

/-- The stopped signer path retains every top-tree query in order, including on a miss. -/
theorem top_call_trace (sk : SecretKey) (m : Message) (h : Hash) :
    let z := initialState SignerLog.sub .sign (sk, m)
    ∃ (t : MachineState) (n : Nat), t.pc = 0x1010 ∧
      t = (evalWithAnswerFn h (BootProof.topCall sk m)).1 ∧
      calls h (BootProof.topCall sk m) = calls h (topTree sk) ∧
      Path h topCut (Signer.Entry.treeState z) t n (calls h (topTree sk)) := by
  dsimp only
  obtain ⟨L, s, d, _, seek, first, hd, _⟩ := Top.Mem.SignerHeap.signer_seek sk m h
  have sim := Top.Mem.SignerHeap.walk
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
  refine ⟨t, d+n, out.pc, ?_, ?_, all⟩
  · exact state.symm
  · exact queried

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

#print axioms returnPrefix
#print axioms walk_fuel
#print axioms top_call_trace
#print axioms topCall_calls_eq
#print axioms keyed_top_state
end Alias29.U2752.LogCap.Price
