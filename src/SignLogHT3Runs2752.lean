import SignLogHT3Steps2752
import HT3LaunchSigner2752

/-!
# The HT3 leaf builder on the log signer

`LeafAll.tree .sign` gives the installed builder only as an interpreter equality (`Runs`).
Run it with a zero return link (`Invariant`), so the installed run cannot fetch past its
return, and replace the link in every state (`relink`).

* `relink_run`: while the installed run with zero link is unfinished after `k` steps, the
  relinked run on the log image is unfinished after `k` steps with the same charges.
* `build`: the builder from its entry `0x5e04` on the log image, with 380723 blocks and
  `treeCycles .sign` cycles, ending at the relinked installed endpoint.
* `build_fixed`: the same as a `FixedSegment`.
-/

namespace Alias29.U2752.SignerLog.HT3Build
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base (execute_pure_ordinary_none)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000

/-- Replace the final state of an execution. -/
def mapState (f : MachineState → MachineState) (e : Execution) : Execution :=
  { e with state := f e.state }

theorem relink_run (r : Word) (h : Hash) : ∀ (k : ℕ) (s : MachineState), Invariant s →
    (evalWithAnswerFn h (execute Signer.image k s)).exit = .unfinished →
    evalWithAnswerFn h (execute image k (relink r s)) =
      mapState (relink r) (evalWithAnswerFn h (execute Signer.image k s))
  | 0, s, _, _ => by
    rw [evaluated_execute_zero, evaluated_execute_zero]
    rfl
  | k+1, s, inv, u => by
    cases hf : fetch Signer.image s with
    | none =>
      exfalso
      simp [execute, hf, evalWithAnswerFn_pure] at u
    | some i =>
      rcases Classical.em (i = .base .ECALL) with e | e
      · subst i
        cases hv : (s.getReg .x5 = 0 && hashArgumentsValid s) with
        | false =>
          exfalso
          simp only [execute, hf, hv, Bool.false_eq_true, if_false] at u
          split at u
          · simp only [evalWithAnswerFn_pure] at u
            split at u <;> cases u
          · simp [evalWithAnswerFn_pure] at u
        | true =>
          obtain ⟨h0, valid⟩ := Bool.and_eq_true _ _ |>.mp hv
          have h0' := of_decide_eq_true h0
          obtain ⟨inv', q, w⟩ := inv.hash r (h (hashInput s)) hf h0' valid
          rw [execute_hash k hf h0' valid, evalWithAnswerFn_bind, evalWithAnswerFn_map] at u ⊢
          rw [execute_hash k q.op q.mode q.valid, evalWithAnswerFn_bind, evalWithAnswerFn_map,
            q.input, w, relink_run r h k _ inv' u]
          rfl
      · cases hs : ordinaryStep s i with
        | none =>
          exfalso
          simp [execute_pure_ordinary_none k hf e hs, evalWithAnswerFn_pure] at u
        | some t =>
          obtain ⟨inv', hf', hs'⟩ := inv.step1 r hf hs
          rw [execute_ordinary k hf hs, evalWithAnswerFn_map] at u ⊢
          rw [execute_ordinary k hf' hs', evalWithAnswerFn_map, relink_run r h k t inv' u]
          rfl

variable {s : MachineState} {seed : BitVec 128}

/-- The builder from its entry on the log image. The endpoint is the installed endpoint of
the zero-link run with the caller's link restored. -/
theorem build (h : Hash) (pc : s.pc = base) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    ∃ t, evalWithAnswerFn h (execute image (LeafAll.treeSteps .sign) s) =
        { exit := .unfinished, state := relink (s.getReg .x1) t,
          cycles := LeafAll.treeCycles .sign, compressions := 380723 } ∧
      LeafAll.Returned .sign h seed (s.setReg .x1 0) t ∧ Invariant t := by
  let a := s.setReg .x1 0
  let r := s.getReg .x1
  have here : Inside a := .inl (by change body s.pc = true; rw [pc]; decide)
  have inv : Invariant a := ⟨rfl,.inr here⟩
  have start : relink r a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨t,run,ret⟩ := LeafAll.tree .sign (s := a) pc index key h
  have eq : evalWithAnswerFn h (execute Signer.image (LeafAll.treeSteps .sign) a) =
      { exit := .unfinished, state := t, cycles := LeafAll.treeCycles .sign,
        compressions := 380723 } := by
    have e := run 0
    rw [Nat.zero_add, evaluated_execute_zero] at e
    simpa [Execution.charge] using e
  have moved := relink_run r h _ a inv (by rw [eq])
  rw [start, eq] at moved
  have final : Invariant t := by
    refine ⟨?_, .inl ?_⟩
    · rw [ret.link]; rfl
    · rw [ret.pc]; rfl
  exact ⟨t, moved, ret, final⟩

/-- The builder as a fixed-hash segment. -/
theorem build_fixed (h : Hash) (pc : s.pc = base) (index : s.getReg .x11 = 0)
    (key : s.getMem 24 ++ s.getMem 16 = seed) :
    ∃ t, LeafAll.Returned .sign h seed (s.setReg .x1 0) t ∧ Invariant t ∧
      FixedSegment image h (Eq (relink (s.getReg .x1) t)) s 380723
        (LeafAll.treeCycles .sign - ORACLE_QUERY_RISCV_CYCLES * 380723) := by
  obtain ⟨t, run, ret, inv⟩ := build h pc index key
  have path := FixedSegment.of_prefix (image := image) (s := s) (h := h)
    (post := Eq (relink (s.getReg .x1) t)) (LeafAll.treeSteps .sign) (by rw [run]; exact fun _ => rfl)
  rw [run] at path
  exact ⟨t, ret, inv, path⟩

#print axioms relink_run
#print axioms build
#print axioms build_fixed
end Alias29.U2752.SignerLog.HT3Build
