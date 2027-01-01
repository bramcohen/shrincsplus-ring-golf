import SignLogLeafSteps2752
import EvaluatedExecuteSplit
import VerificationFixedHash

/-! The original top builder supplies an interpreter equation. With zero
continuation fuel its exit must be unfinished. That rules out any earlier HALT, invalid fetch or fault
and lets us replay exactly those steps with the caller's return link. -/
namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {im : Image} {s t : MachineState} {h : Hash} {l : Builder} {n c b : Nat}

/-- Exact interpreter costs and a fixed-hash segment to the same state. -/
structure Run (im : Image) (h : Hash) (s t : MachineState) (n c b : Nat) : Prop where
  execute : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel+n) s) =
    (evalWithAnswerFn h (Riscv.execute im fuel t)).charge c b
  fixed : ∃ o, c = o + 130 * b ∧ FixedSegment im h (Eq t) s b o

theorem Run.before {u : MachineState} {j d : Nat} (run : Run im h s t n c b)
    (front : Steps im u j d s) : Run im h u t (j+n) (d+c) b := by
  obtain ⟨o,price,fixed⟩ := run.fixed
  refine ⟨fun fuel => ?_,_,?_,.steps front fixed⟩
  · rw [Nat.add_comm j n,← Nat.add_assoc,front.execute,evalWithAnswerFn_map,run.execute,
      charge_charge,Nat.zero_add]
  · omega

theorem Run.after {u : MachineState} {j d : Nat} (run : Run im h s t n c b)
    (last : Steps im t j d u) : Run im h s u (n+j) (c+d) b := by
  obtain ⟨o,price,fixed⟩ := run.fixed
  refine ⟨fun fuel => ?_,o+(d+0),by omega,?_⟩
  · rw [Nat.add_comm n j,← Nat.add_assoc,run.execute,last.execute,evalWithAnswerFn_map,
      charge_charge,Nat.add_zero]
  · refine fixed.bind (b' := 0) ?_
    rintro _ rfl
    exact .steps last (.next rfl)

private theorem prepend_hash {u : MachineState} {q : Query}
    (op : Issued.QueryAt im q u) (run : Run im h (writeHash u (h q)) t n c b) :
    Run im h u t (n+1) (ORACLE_QUERY_RISCV_CYCLES*q.blocks+c) (q.blocks+b) := by
  have eq := op.input
  subst q
  obtain ⟨o,price,fixed⟩ := run.fixed
  refine ⟨fun fuel => ?_,o,?_,.hash op.op op.mode op.valid fixed⟩
  · rw [← Nat.add_assoc,evaluated_hash_step h _ op.op op.mode op.valid,run.execute,charge_charge]
  · change 130 * _ + c = _
    omega

private theorem same_fetch {i : Instruction} (inv : Invariant l s) (r : Word)
    (op : fetch Signer.image s = some i) (target : im = image ∨ im = Signer.image) :
    fetch im (relink r s) = fetch image (relink r s) := by
  obtain ⟨_,here,same,_⟩ := inv.fetched op
  rcases target with rfl | rfl
  · rfl
  · rw [here.active]
    exact op.trans same.symm

private theorem transfer_one {d : Nat} (step : Steps image s 1 d t)
    (same : fetch im s = fetch image s) : Steps im s 1 d t := by
  cases step with
  | step op hs rest =>
    cases rest
    exact .step (same.trans op) hs (.refl _)

/-- Transfer any unfinished interpreter prefix, with its actual block
charge. No restriction on the query values or the continuation fuel. -/
theorem Invariant.run (inv : Invariant l s) (r : Word) (target : im = image ∨ im = Signer.image)
    (ok : (evalWithAnswerFn h (Riscv.execute Signer.image n s)).exit = .unfinished) :
    let e := evalWithAnswerFn h (Riscv.execute Signer.image n s)
    Run im h (relink r s) (relink r e.state) n e.cycles e.compressions := by
  induction n generalizing s with
  | zero =>
    rw [evaluated_execute_zero]
    exact ⟨fun _ => Execution.charge_zero _ |>.symm,0,rfl,.next rfl⟩
  | succ n ih =>
    rcases hf : fetch Signer.image s with _ | i
    · rw [evaluated_fetch_none h n hf] at ok
      contradiction
    rcases Classical.em (i = .base .ECALL) with ecall | ecall
    · subst i
      by_cases valid : s.getReg .x5 = 0 ∧ hashArgumentsValid s = true
      · rw [evaluated_hash_step h n hf valid.1 valid.2] at ok ⊢
        obtain ⟨next,op,eq⟩ := inv.hash r (h (hashInput s)) hf valid.1 valid.2
        have ask : Issued.QueryAt im (hashInput s) (relink r s) :=
          ⟨(same_fetch inv r hf target).trans op.op,op.mode,op.valid,op.input⟩
        refine prepend_hash ask ?_
        rw [eq]
        exact ih next ok
      by_cases halt : s.getReg .x5 = 1
      · rw [evaluated_halt h n hf halt] at ok
        split at ok <;> contradiction
      by_cases mode : s.getReg .x5 = 0
      · have bad : hashArgumentsValid s = false := by
          cases e : hashArgumentsValid s
          · rfl
          · exact absurd ⟨mode,e⟩ valid
        rw [evaluated_ecall_rejected h n hf mode bad] at ok
        contradiction
      rw [evaluated_ecall_unsupported h n hf mode halt] at ok
      contradiction
    rcases hs : ordinaryStep s i with _ | u
    · rw [evaluated_ordinary_none h n hf ecall hs] at ok
      contradiction
    rw [evaluated_ordinary_step h n hf hs] at ok ⊢
    obtain ⟨next,step⟩ := inv.steps r (.step hf hs (.refl _))
    rw [Nat.add_comm n 1]
    simpa only [Execution.charge,Nat.add_zero,Nat.zero_add] using
      (ih next ok).before (transfer_one step (same_fetch inv r hf target))

#print axioms Run.before
#print axioms Run.after
#print axioms Invariant.run
end Alias29.U2752.SignerLog.Leaf
