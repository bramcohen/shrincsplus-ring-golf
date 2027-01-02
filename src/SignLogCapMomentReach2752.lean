import VerificationFixedHash
import EvaluatedExecuteSplit
import ExecuteUnfinished

/-! # Fixed-hash segments bound the evaluated run (CERT.3.2.T, transfer)

See docs/reduction/SignLogCapMomentTrace2752.md, section "Segment transfer".

A `FixedSegment image h P s b o` is a path bound. The moment leaves need its consequence for the
evaluated run. `FixedSegment.reach` shows that the run from `s` reaches, within some fuel `k`
and at most `b` blocks, either a continuing state satisfying `P` or its exit. `reach_after`
restates this inside a longer run at a time `n` at which that run is unfinished in state `s`.
-/

namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false

variable {image : Image} {h : Hash} {P : MachineState → Prop}

/-- A fixed-hash segment is reached by the evaluated run: some fuel `k` gives at most `b`
blocks and either an unfinished state with `P` or an exit. -/
theorem FixedSegment.reach {s : MachineState} {b o : Nat} (run : FixedSegment image h P s b o) :
    ∃ k, (evalWithAnswerFn h (execute image k s)).compressions ≤ b ∧
      (((evalWithAnswerFn h (execute image k s)).exit = .unfinished ∧
          P (evalWithAnswerFn h (execute image k s)).state) ∨
        (evalWithAnswerFn h (execute image k s)).exit ≠ .unfinished) := by
  induction run with
  | next hp =>
    refine ⟨0, ?_, .inl ⟨?_, ?_⟩⟩
    · simp [execute, evalWithAnswerFn_pure]
    · simp [execute, evalWithAnswerFn_pure]
    · simpa [execute, evalWithAnswerFn_pure] using hp
  | @closed s b o path =>
    have all := (FixedSegment.closed (post := fun _ => False) (h := h) path).sound
    let n := o + ORACLE_QUERY_RISCV_CYCLES * b
    obtain ⟨hb, ho⟩ := all (n + 1)
    have cost := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
    rw [Execution.residual_add (execute_hashCharged _ h _ _)] at cost
    refine ⟨n + 1, hb, .inr fun live => ?_⟩
    exact Nat.not_succ_le_self n ((execute_unfinished_steps_le _ h _ _ live).trans cost)
  | @steps s t k c b o steps _ ih =>
    obtain ⟨k', hb, hk⟩ := ih
    refine ⟨k' + k, ?_⟩
    rw [steps.execute k', evalWithAnswerFn_map]
    simp only [Execution.charge, Nat.zero_add]
    exact ⟨hb, hk⟩
  | @hash s b o hf h0 hv _ ih =>
    obtain ⟨k, hb, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [execute_hash k hf h0 hv, evalWithAnswerFn_bind, evalWithAnswerFn_map]
    simp only [Execution.charge]
    exact ⟨Nat.add_le_add_left hb _, hk⟩
  | weaken _ hb _ ih =>
    obtain ⟨k, hk, hr⟩ := ih
    exact ⟨k, hk.trans hb, hr⟩

/-- Inside a longer run: if the run from `z` is unfinished at time `n` in a state with a
fixed-hash segment, then some later time `n + k` adds at most `b` blocks and is either an
unfinished state with `P` or an exit. -/
theorem FixedSegment.reach_after {z : MachineState} {n b o : Nat}
    (open_ : (evalWithAnswerFn h (execute image n z)).exit = .unfinished)
    (run : FixedSegment image h P (evalWithAnswerFn h (execute image n z)).state b o) :
    ∃ k, (evalWithAnswerFn h (execute image (n + k) z)).compressions ≤
        (evalWithAnswerFn h (execute image n z)).compressions + b ∧
      (((evalWithAnswerFn h (execute image (n + k) z)).exit = .unfinished ∧
          P (evalWithAnswerFn h (execute image (n + k) z)).state) ∨
        (evalWithAnswerFn h (execute image (n + k) z)).exit ≠ .unfinished) := by
  obtain ⟨k, hb, hk⟩ := run.reach
  refine ⟨k, ?_⟩
  rw [evaluated_execute_split image h n z k]
  simp only [resume, open_, if_true, Execution.charge]
  exact ⟨Nat.add_le_add_left hb _, hk⟩

#print axioms FixedSegment.reach
#print axioms FixedSegment.reach_after

end ShrincsGolf.Riscv
