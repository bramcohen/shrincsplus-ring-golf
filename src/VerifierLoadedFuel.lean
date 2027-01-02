import VerifierUnaryReply
import EvaluatedExecuteSplit

/-! Recover a fixed-HASH segment from an evaluated prefix. A shorter
run cannot have halted before an unfinished prefix. -/
namespace Alias29.U2752.Verifier.LoadedPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {im : Image} {s t : MachineState} {h : Hash} {i j b : ℕ}

/-- The open counterpart of FixedSegment.of_finished. All fuel is
consumed, and execution can continue at the observed machine state. -/
theorem unfinished (i : ℕ)
    (live : (evalWithAnswerFn h (Riscv.execute im i s)).exit = .unfinished) :
    let r := evalWithAnswerFn h (Riscv.execute im i s)
    FixedSegment im h (Eq r.state) s r.compressions r.residual := by
  induction i generalizing s with
  | zero =>
    rw [evaluated_execute_zero]
    exact .next rfl
  | succ n ih =>
    cases hf : fetch im s with
    | none => simp [Riscv.execute, hf] at live
    | some op =>
      rcases Classical.em (op = .base .ECALL) with e | e
      · subst op
        cases hv : (s.getReg .x5 = 0 && hashArgumentsValid s) with
        | false =>
          simp only [Riscv.execute, hf, hv, Bool.false_eq_true, if_false] at live
          split at live
          · rw [evalWithAnswerFn_pure] at live
            split at live <;> contradiction
          · contradiction
        | true =>
          obtain ⟨h0, valid⟩ := Bool.and_eq_true _ _ |>.mp hv
          have step := execute_hash n hf (of_decide_eq_true h0) valid
          rw [step, evalWithAnswerFn_bind, evalWithAnswerFn_map] at live ⊢
          simp only [Execution.charge, Execution.residual, Nat.mul_add, Nat.add_sub_add_left]
          exact .hash hf (of_decide_eq_true h0) valid (ih live)
      · cases hs : ordinaryStep s op with
        | none => rw [execute_pure_ordinary_none n hf e hs, evalWithAnswerFn_pure] at live
                  contradiction
        | some u =>
          rw [execute_ordinary n hf hs, evalWithAnswerFn_map] at live ⊢
          have paid := execute_hashCharged im h n u
          unfold HashCharged at paid
          simp only [Execution.charge, Execution.residual, Nat.zero_add, Nat.add_sub_assoc paid]
          exact .steps (.step hf hs (.refl u)) (ih live)

/-- Extract both the exact ordinary charge and the composable proof
from an interpreter equality expressed with total cycles. -/
theorem of_exact
    (eq : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel t)).charge j b) :
    130*b ≤ j ∧ Unary.Run h s t i (j-130*b) b := by
  have out := eq 0
  rw [Nat.zero_add, evaluated_execute_zero] at out
  change evalWithAnswerFn h (Riscv.execute image i s) = ⟨.unfinished,t,j+0,b+0⟩ at out
  rw [Nat.add_zero, Nat.add_zero] at out
  have paid := execute_hashCharged image h i s
  rw [out] at paid
  change 130*b ≤ j at paid
  have seg := unfinished (im := image) (h := h) (s := s) i (by rw [out])
  rw [out] at seg
  refine ⟨paid,seg,?_⟩
  rw [Nat.sub_add_cancel paid]
  exact eq

theorem shorter (run : Unary.Run h s t i j b) (n : ℕ) (le : n ≤ i) :
    let r := evalWithAnswerFn h (Riscv.execute image n s)
    r.exit = .unfinished ∧ r.compressions ≤ b ∧ r.residual ≤ j ∧ r.cycles ≤ j+130*b := by
  have endState := run.execute 0
  rw [Nat.zero_add, evaluated_execute_zero, ← Nat.add_sub_of_le le,
    evaluated_execute_split] at endState
  let r := evalWithAnswerFn h (Riscv.execute image n s)
  have live : r.exit = .unfinished := by
    by_contra done
    rw [resume_of_ne _ _ done] at endState
    exact done (congrArg Execution.exit endState)
  let u := evalWithAnswerFn h (Riscv.execute image (i-n) r.state)
  have charged : u.charge r.cycles r.compressions = ⟨.unfinished,t,j+130*b,b⟩ := by
    rw [resume, if_pos live] at endState
    exact endState
  have cost := congrArg Execution.cycles charged
  have blocks := congrArg Execution.compressions charged
  have tail : 130*u.compressions ≤ u.cycles := execute_hashCharged _ _ _ _
  change r.cycles + u.cycles = j+130*b at cost
  change r.compressions + u.compressions = b at blocks
  change r.exit = .unfinished ∧ r.compressions ≤ b ∧
    r.cycles - 130*r.compressions ≤ j ∧ r.cycles ≤ j+130*b
  exact ⟨live,by omega,by omega,by omega⟩

end Alias29.U2752.Verifier.LoadedPath
