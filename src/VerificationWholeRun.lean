import Verification2752
import VerificationBlockCount
import VerificationSegment
import ExecuteUnfinished

/-! Checklist 3.0.6 and 3.0.7 at the interface to the verify image.
The remaining image obligation is a decomposition into checked segments
from every initial state. The decomposition contains no evaluated run. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64

open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind hQuery)

/-- The one-block fold and optional one-block repeat of Alias29TreeDouble.
The second payload may depend on the first answer. Both charges here are
computed by the oracle counter, independently of the path coordinates. -/
theorem VerifyPlan.leaf_blocks (p : VerifyPlan) (i : Fin 4) (h : Hash)
    (first : Bytes 64) (second : BitVec 256 → Bytes 64) :
    compBlocks h (hQuery ⟨0, first⟩ >>= fun a =>
      if p.doubled i then hQuery ⟨0, second a⟩ else pure a) = p.leaf i := by
  rw [compBlocks_bind]
  cases hd : p.doubled i <;> simp [VerifyPlan.leaf, hd, Query.blocks]

/-- Consecutive budgets. At a boundary only continuing states have to pay
for another phase. The empty list permits a final hash-free exit. -/
def Phases (image : Image) : List Nat → MachineState → Nat → Prop
  | [], s, ordinary => Segment image (fun _ => False) s 0 ordinary
  | b :: bs, s, ordinary =>
    ∃ (post : MachineState → Prop) (cost rest : Nat), cost + rest ≤ ordinary ∧
      Segment image post s b cost ∧ ∀ t, post t → Phases image bs t rest

theorem Phases.close {image : Image} {bs : List Nat} {s : MachineState} {ordinary : Nat}
    (run : Phases image bs s ordinary) :
    Segment image (fun _ => False) s bs.sum ordinary := by
  induction bs generalizing s ordinary with
  | nil => exact run
  | cons b bs ih =>
    obtain ⟨post, cost, rest, h, stage, tail⟩ := run
    exact (stage.bind fun t ht => ih (tail t ht)).weaken (by simp) h

/-- The digest can affect the decoded coordinates. Choose them *after*
that query and use the same pair for both the root and the hypertree.
No range, acceptance or hash hypothesis is imposed on the initial input. -/
def CheckedPath (image : Image) (p : VerifyPlan) (s : MachineState) (ordinary : Nat) : Prop :=
  ∃ (post : MachineState → Prop) (cost rest : Nat), cost + rest ≤ ordinary ∧
    Segment image post s 1 cost ∧
    ∀ t, post t → ∃ col row, Phases image (Cycles.ring :: p.stages col row) t rest

theorem CheckedPath.close {image : Image} {p : VerifyPlan} {s : MachineState} {o : Nat}
    (run : CheckedPath image p s o) : Segment image (fun _ => False) s p.blocks o := by
  obtain ⟨post, cost, rest, h, first, tail⟩ := run
  have cap : ∀ t, post t → Segment image (fun _ => False) t (p.blocks - 1) rest := by
    intro t ht
    obtain ⟨col, row, path⟩ := tail t ht
    have := p.total col row
    exact path.close.weaken (by rw [List.sum_cons]; omega) le_rfl
  exact (first.bind cap).weaken (by unfold VerifyPlan.blocks; omega) h

/-- The image-specific obligation. Proofs can use existing `Steps` theorems
for ordinary stretches. Every HASH is charged at its actual query length. -/
def CheckedVerify (s : Submission) (p : VerifyPlan) (ordinary : Nat) : Prop :=
  ∀ input : Input s.sizes .verify,
    CheckedPath (s.image .verify) p (initialState s .verify input) ordinary

variable {s : Submission} {p : VerifyPlan} {o : Nat}

/-- 3.0.7. No ordinary-cycle ceiling is required for the layout bound.
This also covers faults and executions cut off by the fuel limit. -/
theorem verify_count_input_independent
    (paths : ∀ input : Input s.sizes .verify, ∃ ordinary,
      CheckedPath (s.image .verify) p (initialState s .verify input) ordinary)
    (h : Hash) (input : Input s.sizes .verify) :
    (evalWithAnswerFn h (s.run .verify input)).compressions ≤ p.blocks := by
  obtain ⟨_, run⟩ := paths input
  rw [s.run_compressions]
  exact (run.close.sound h CYCLE_LIMIT).1

/-- Exact cost of the two allowances, prior to comparison with contest limits. -/
def verifyCycles (p : VerifyPlan) (ordinary : Nat) :=
  ordinary + ORACLE_QUERY_RISCV_CYCLES * p.blocks

/-- 3.0.6. Both bounds and an actual exit, with the cycle price parameterized
so that a change in the compression count does not hide a termination result. -/
theorem verify_whole_run (paths : CheckedVerify s p o)
    (fuel : verifyCycles p o < CYCLE_LIMIT) (h : Hash) (input : Input s.sizes .verify) :
    let r := evalWithAnswerFn h (execute (s.image .verify) CYCLE_LIMIT
      (initialState s .verify input))
    r.compressions ≤ p.blocks ∧ r.residual ≤ o ∧ r.cycles ≤ verifyCycles p o ∧
      r.exit ≠ .unfinished := by
  obtain ⟨hb, ho⟩ := (paths input).close.sound h CYCLE_LIMIT
  have hc := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at hc
  refine ⟨hb, ho, hc, fun hu => ?_⟩
  exact (not_le_of_gt fuel) ((execute_unfinished_steps_le _ h _ _ hu).trans hc)

/-- Maximum uniform ordinary allowance when the block cap is tight. -/
theorem cycle_room {p : VerifyPlan} (h : p.blocks = 2257) (o : Nat) :
    verifyCycles p o ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE ↔ o ≤ 256990 := by
  rw [verifyCycles, h]
  change o + 293410 ≤ 550400 ↔ _
  omega

/-- Use the plan's actual allowance, including when the schedule is cheaper. -/
theorem verify_limits (hs : s.sizes = size) (paths : CheckedVerify s p o)
    (digits : p.digitSum ≤ 1660 + p.singles)
    (ordinary : verifyCycles p o ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE) :
    s.VerificationCycles (verifyCycles p o) ∧
    verifyCycles p o ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  have fuel := lt_of_le_of_lt ordinary (by decide +kernel :
    size.signature * VERIFICATION_CYCLES_PER_BYTE < CYCLE_LIMIT)
  have cycles : s.VerificationCycles (verifyCycles p o) := by
    rw [s.verificationCycles_iff_execute]
    exact fun h input => (verify_whole_run paths fuel h input).2.2.1
  refine ⟨cycles, hs.symm ▸ ordinary, ?_, fun h input => lt_of_le_of_lt (cycles h input) fuel⟩
  intro h input
  rw [congrArg Sizes.signature hs, compression_limit_iff]
  have hb := verify_count_input_independent (s := s) (p := p)
    (fun i => ⟨o, paths i⟩) h input
  exact hb.trans (p.fits_iff.mpr digits)

/-- Discharge the two premises of `of_run_bounds` from local evidence at
the old ordinary allowance. No whole-execution inequality is assumed. -/
theorem verify_at_old_allowance (hs : s.sizes = size)
    (paths : CheckedVerify s p Cycles.verifyAux) (digits : p.digitSum ≤ 1660 + p.singles) :
    s.VerificationCycles cycleBound ∧
    cycleBound ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  apply of_run_bounds s hs
  intro h input
  obtain ⟨hb, ho⟩ := (paths input).close.sound h CYCLE_LIMIT
  exact ⟨hb.trans (p.fits_iff.mpr digits), ho⟩

#print axioms VerifyPlan.leaf_blocks
#print axioms Phases.close
#print axioms CheckedPath.close
#print axioms verify_count_input_independent
#print axioms verify_whole_run
#print axioms cycle_room
#print axioms verify_limits
#print axioms verify_at_old_allowance
end Alias29.U2752

-- rss41002
