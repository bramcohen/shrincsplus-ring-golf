import Admission2752
import VerificationAcross
import SignLoopTermination
import KeygenTreeMoment
import SignAverageMoment
import IssuedSignatures

/-! Section 3.8. Assemble the seven execution and cost fields for one
submission from the local obligations of Sections 3.1 to 3.7. All three
images and all local witnesses are inputs. Security is a separate input. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Alias29.Contest VerifyStages
open scoped BigOperators
set_option autoImplicit false

/-- The top tree is the only variable charge. A single local path
supplies key generation, including the fallback, and termination. -/
structure KeyEvidence (s : Submission) (A : Type) where
  plan : Keygen.Plan A
  budget : Keygen.Budget
  fits : budget.bound < CYCLE_LIMIT
  path : ∀ sk, Keygen.Local s budget plan sk
  table : SecretKey → Finset Query
  covers : ∀ sk, footprint (liftM (plan.tree sk) : OracleComp World _) ⊆ table sk
  cost : ∀ sk, (𝔼 g, blockRate BUDGET_KEYGEN ^
      compBlocks (extend (table sk) ∅ g) (plan.tree sk)) ≤ blockRate BUDGET_KEYGEN ^ 395260

/-- Two counters govern the signing path, including failures. The
issued-signature proof uses the same counters, images and wire. -/
structure MachineEvidence (s : Submission) (Salt Body : Type) (ordinary : ℕ) where
  fuel : ℕ
  slots : ℕ
  slots_fit : slots < 2^64
  prices : SignLoop.Plan
  registers : SignLoop.Registers
  sign_path : SignLoop.Checked s prices registers fuel slots
  sign_room : prices.cycles fuel slots < CYCLE_LIMIT
  verify_room : ordinary ≤ 256990
  verify_path : ∀ (h : Hash) (input : Input s.sizes .verify),
    Across (s.image .verify) h (initialState s .verify input) VerifyPlan.candidate.blocks ordinary
  wire : Issued.Wire s.sizes.signature Salt Body
  query : Message → Salt → Query
  accepts : Hash → Message → PublicKey → Body → BitVec 256 → Prop
  issue : ∀ (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey),
    (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
    Issued.Signing s wire h sk m (query m) (accepts h m pk) fuel slots
  verify : ∀ h m pk, Issued.Verify s wire h m pk (query m) (accepts h m pk)

/-- Charge the shared event once. Either bound every remaining failure
directly, or use the signing moment for expensive runs and cover cheaper
failures on the same table. Neither route needs a metered cutoff. -/
inductive FailureEvidence (s : Submission)
    (model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk,m)))
    (lost : SecretKey → OracleComp HashSpec Bool) (eK : ENNReal) : Prop where
  | direct (eT : ENNReal)
    (tail : ∀ sk m, Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint (lost sk) (s.run .sign (sk,m)))] ≤ eT)
    (budget : eK + 2^256 * eT ≤ FAILURE)
  | split (small : eK ≤ 28 / 2^133)
    (covers : ∀ sk m, footprint (liftM (CostBound.joint (lost sk) (s.run .sign (sk,m))) :
      OracleComp World _) ⊆ (model sk).queries)
    (early : ∀ sk, (model sk).earlyMass (lost sk) ≤ 1 / (2 : ℝ)^389)

structure AverageEvidence (s : Submission) where
  model : ∀ sk : SecretKey, AverageSign (fun m => s.run .sign (sk,m))
  lost : SecretKey → OracleComp HashSpec Bool
  eK : ENNReal
  key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK
  failures : FailureEvidence s model lost eK

/-- Price the verifier at its supplied ordinary allowance plus 130
cycles for each of the 2,257 allowed compression blocks. -/
theorem certificate_of_paths {A Salt Body : Type} {ordinary : ℕ} {kg sg vf : Image}
    (ks : kg.byteSize < MAX_PROGRAM_BYTES) (ss : sg.byteSize < MAX_PROGRAM_BYTES)
    (vs : vf.byteSize < MAX_PROGRAM_BYTES)
    (k : KeyEvidence (submission kg sg vf) A)
    (m : MachineEvidence (submission kg sg vf) Salt Body ordinary)
    (a : AverageEvidence (submission kg sg vf))
    (security : (submission kg sg vf).Security) :
    Certificate (submission kg sg vf) (ordinary + 293410) := by
  let s := submission kg sg vf
  obtain ⟨key, keyEnd⟩ := Keygen.total_and_terminates k.path k.fits
  obtain ⟨cycles, ceiling, blocks, verifyEnd⟩ := fixed_candidate_limits
    (s := s) rfl m.verify_room (fun h i => (m.verify_path h i).close)
  have room : ordinary + 293410 < CYCLE_LIMIT :=
    lt_of_le_of_lt (Nat.add_le_add_right m.verify_room _) (by decide +kernel)
  have agree := Issued.verify_sign m.wire m.query m.accepts m.issue m.verify cycles room
  have kgMoment : ∀ sk, s.budgetMoment sk .keygen BUDGET_KEYGEN ≤
      (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER := fun sk =>
    ((k.path sk).budget_iff k.fits _ (k.covers sk)).mpr (k.cost sk)
  have honest : s.Completeness ∧ s.CompressionBudgets := by
    cases a.failures with
    | direct eT tail budget =>
      exact ⟨s.completeness_of_lost_key_run a.lost a.eK eT key agree a.key tail budget,
        s.compressionBudgets_iff.mpr ⟨kgMoment, fun sk =>
          (s.signMoment_le_direct sk).trans (a.model sk).direct⟩⟩
    | split small covers early =>
      exact s.honest_fields_of_average kgMoment a.model key agree a.lost a.eK small a.key covers early
  exact ⟨(admission_iff kg sg vf).mpr ⟨ks, ss, vs⟩, honest.1, honest.2, cycles,
    ceiling, blocks, security, s.termination_of_cases keyEnd
      (m.sign_path.terminates m.slots_fit m.sign_room) verifyEnd⟩

#print axioms certificate_of_paths
end Alias29.U2752
