import Uniform2752GiveUpRates
import FreshRetryRows
import SignLoopTermination

/-! Built in isolation before landing. Image-independent part of E47c (digest vs signer gap),
E51c (H3 link), E46n (fresh_visit), E49b (reference_limits).  `SignerSpec` lists exactly what the
2,752 signer image must supply; each theorem uses only those fields and names from main.
Gaps (not proved here, they are the fields): the mark program, the history-scan loop, the
stage-exit property of the visit, the cost plan `Checked`.
See specs/image-abstract2.md for the field-to-hypothesis map. -/
namespace Uniform2752.ImageAbstract2
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History)
open Finset ShrincsGolfCandidate.Match
open scoped Classical
set_option autoImplicit false

/-- Stage -> row index of `FreshRetry.Visit` (owner 0, first 1, second 2, third 3). -/
def stageIdx : Stage → Fin 4
  | .owner => 0
  | .first => 1
  | .second => 2
  | .third => 3

/-- What the 2,752 sign image must supply.  `s` the submission, `Ω` the fresh sample space of
a visit (in use: `D → BitVec 256`), `Out` the visit's issue result. -/
structure SignerSpec (s : Submission) (Ω : Type) [Fintype Ω] (Out : Type) where
  /-- E47c, mark-computation spec: the mark the code computes into x24 from the packet. -/
  compute : Uniform2752.Digest.Mark
  /-- the mark of the candidate (the one `Digest.select` uses) -/
  mark : Uniform2752.Digest.Mark
  mark_spec : ∀ pk, compute pk = mark pk
  /-- E47c, history-scan loop spec: the machine's loop over stored failures. -/
  scan : History Uniform2752.Digest.Place → Uniform2752.Digest.Place → Bool
  scan_spec : ∀ fs p, scan fs p = true ↔ Uniform2752.Digest.blocked fs p
  /-- E47c Target: the machine, from the sign-loop head on digest `a` with failure memory `fs`,
  reaches the issue pc with registers decoding `p` (`some p`), or the skip pc (`none`). -/
  run : History Uniform2752.Digest.Place → BitVec 256 → Option Uniform2752.Digest.Place
  run_eq : ∀ fs a, run fs a =
    (match Uniform2752.Digest.pick compute a with
     | none => none
     | some p => if scan fs p = true then none else some p)
  /-- E51c/E46n, the real visit and its fresh table `tb w` (w the redraw), salt of the attempt. -/
  visit : Salt → BitVec 256 → Uniform2752.Digest.Place → OracleComp HashSpec (Stage ⊕ Out)
  tb : Ω → Hash
  salt : Salt
  /-- digest-layout embedding: the four rows (address embeddings, policies, shortage ceilings)
  of the visit at the selected place `p` of digest `a`. -/
  v : BitVec 256 → Uniform2752.Digest.Place → Uniform2752.FreshRetry.Visit Ω
  /-- H3, the image property: exit with `inl st` means the scan of row `stageIdx st` was short
  or stopped (offers or 14 rejection slots spent). -/
  exit_fails : ∀ a p w st, evalWithAnswerFn (tb w) (visit salt a p) = Sum.inl st →
    ((v a p).row (stageIdx st)).fails w
  /-- E46n: the fresh retry event at `(a,p)`; it is a visit exit with some `inl`. -/
  Retry : BitVec 256 → Uniform2752.Digest.Place → Ω → Prop
  retry_exit : ∀ a p w, Retry a p w → ∃ st, evalWithAnswerFn (tb w) (visit salt a p) = Sum.inl st
  /-- E49b: the 2,752 images for `reference_limits`. -/
  finish : Nat
  finish_le : finish ≤ Alias29.Cycles.onceAux
  r : Alias29.U2752.SignLoop.Registers
  checked25 : Alias29.U2752.SignLoop.Checked s (Alias29.U2752.SignLoop.reference finish) r (2^25) 26
  checked26 : Alias29.U2752.SignLoop.Checked s (Alias29.U2752.SignLoop.reference finish) r (2^26) 26

variable {s : Submission} {Ω : Type} [Fintype Ω] {Out : Type}

/-! ### E47c -/

/-- The machine's selection is the candidate's `select`. -/
theorem gap_of_spec (S : SignerSpec s Ω Out) (fs : History Uniform2752.Digest.Place)
    (a : BitVec 256) : S.run fs a = Uniform2752.Digest.select S.mark fs a := by
  have hm : S.compute = S.mark := funext S.mark_spec
  rw [S.run_eq, hm]
  unfold Uniform2752.Digest.select
  cases hp : Uniform2752.Digest.pick S.mark a with
  | none => rfl
  | some p =>
    by_cases hb : Uniform2752.Digest.blocked fs p
    · have h1 : S.scan fs p = true := (S.scan_spec fs p).2 hb
      simp [h1, hb]
    · have h1 : ¬ S.scan fs p = true := fun h => hb ((S.scan_spec fs p).1 h)
      simp [h1, hb]

/-- Machine accepts with place `p` iff the digest picks `p` and `p` is not blocked. -/
theorem gap_iff_of_spec (S : SignerSpec s Ω Out) (fs : History Uniform2752.Digest.Place)
    (a : BitVec 256) (p : Uniform2752.Digest.Place) :
    S.run fs a = some p ↔ Uniform2752.Digest.pick S.mark a = some p ∧
      ¬ Uniform2752.Digest.blocked fs p := by
  rw [gap_of_spec S fs a]
  exact Uniform2752.Digest.select_iff (mark := S.mark) (fs := fs) a p

/-- The `same` hypothesis of `Uniform2752.Digest.step_le` for any job whose selection is the
machine's. -/
theorem same_of_spec (S : SignerSpec s Ω Out) (J : Job Uniform2752.Digest.Place Out)
    (fs : History Uniform2752.Digest.Place) (hJ : ∀ a, J.select fs a = S.run fs a) :
    J.select fs = Uniform2752.Digest.select S.mark fs :=
  funext fun a => (hJ a).trans (gap_of_spec S fs a)

/-! ### E51c -/

/-- H3: a failing stage of the real visit fails the visit sample. -/
theorem h3_link_of_spec (S : SignerSpec s Ω Out) (a : BitVec 256)
    (p : Uniform2752.Digest.Place) (w : Ω) (st : Stage)
    (he : evalWithAnswerFn (S.tb w) (S.visit S.salt a p) = Sum.inl st) :
    (S.v a p).fails w := by
  have h := S.exit_fails a p w st he
  cases st
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-! ### E46n -/

/-- `fresh_visit` at one `(a,p)`, over the abstract sample space: the same shape as
`CandidateJob.fresh_visit` after unfolding `retried (Refresh.frame ..) = 1` to `Retry`. -/
theorem fresh_visit_of_spec (S : SignerSpec s Ω Out) (a : BitVec 256)
    (p : Uniform2752.Digest.Place) :
    ∃ v : Uniform2752.FreshRetry.Visit Ω, ∀ w, S.Retry a p w → v.fails w :=
  ⟨S.v a p, fun w hr => by
    obtain ⟨st, he⟩ := S.retry_exit a p w hr
    exact h3_link_of_spec S a p w st he⟩

/-- Corrected, weaker form that consumers can use: per place, the fresh retry probability is at
most `sumShare`.  (If a measured per-place rate exceeds this, the pointwise `fresh_visit` is
false as stated; see specs/image-abstract2.md.) -/
theorem fresh_prob_of_spec (S : SignerSpec s Ω Out) (a : BitVec 256)
    (p : Uniform2752.Digest.Place) :
    pr (S.Retry a p) ≤ (Uniform2752.FreshRetry.sumShare : ℝ) :=
  (pr_mono fun w hr => by
    obtain ⟨st, he⟩ := S.retry_exit a p w hr
    exact h3_link_of_spec S a p w st he).trans (Uniform2752.FreshRetry.Visit.le (S.v a p))

/-! ### E49b -/

/-- `reference_limits` with the image's own two `Checked` facts: numeric limits, plus a cycle
bound below `CYCLE_LIMIT` for every hash and input, at fuel `2^25` and `2^26`. -/
theorem reference_limits_of_spec (S : SignerSpec s Ω Out) :
    ((Alias29.U2752.SignLoop.reference S.finish).blocks.total (2^25) 26 = 227268934 ∧
     (Alias29.U2752.SignLoop.reference S.finish).cycles (2^25) 26 = 59467914658 ∧
     (Alias29.U2752.SignLoop.reference S.finish).cycles (2^25) 26 < CYCLE_LIMIT ∧
     (Alias29.U2752.SignLoop.reference S.finish).blocks.total (2^26) 26 = 260823366 ∧
     (Alias29.U2752.SignLoop.reference S.finish).cycles (2^26) 26 = 67856522658 ∧
     (Alias29.U2752.SignLoop.reference S.finish).cycles (2^26) 26 < CYCLE_LIMIT) ∧
    (∀ (h : Hash) (i : Input s.sizes .sign),
      (evalWithAnswerFn h (s.run .sign i)).cycles < CYCLE_LIMIT) := by
  have hl := Alias29.U2752.SignLoop.reference_limits S.finish_le
  refine ⟨hl, ?_⟩
  intro h i
  exact Alias29.U2752.SignLoop.Checked.terminates S.checked25 (by norm_num) hl.2.2.1 h i

/-- The same at fuel `2^26`. -/
theorem reference_limits26_of_spec (S : SignerSpec s Ω Out) (h : Hash) (i : Input s.sizes .sign) :
    (evalWithAnswerFn h (s.run .sign i)).cycles < CYCLE_LIMIT :=
  Alias29.U2752.SignLoop.Checked.terminates S.checked26 (by norm_num)
    (Alias29.U2752.SignLoop.reference_limits S.finish_le).2.2.2.2.2 h i

#print axioms gap_of_spec
#print axioms gap_iff_of_spec
#print axioms same_of_spec
#print axioms h3_link_of_spec
#print axioms fresh_visit_of_spec
#print axioms fresh_prob_of_spec
#print axioms reference_limits_of_spec
#print axioms reference_limits26_of_spec
end Uniform2752.ImageAbstract2
