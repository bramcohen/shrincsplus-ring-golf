import SignPartialStrict
import CandidateKeygenStrict

/-! UNTESTED. The candidate's `Termination` reduced to the remaining sign execution premises and a
verification cycle ceiling below `CYCLE_LIMIT`. Keygen is unconditional
(`candidate_keygen_cycles_lt`). Sign needs, for each key and message, some attempt step and guard
satisfying the exact `attempts` and `guard` premises of `sign_cycles_lt_of_attempts`; `Shared` is
already discharged. Verification takes any ceiling `C < CYCLE_LIMIT`. -/

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme Startup
open FieldTree.Sr

/-- The open sign premises for one key and message. -/
def SignPremises (sk : SecretKey) (msg : Message) : Prop :=
  ∃ (step : Picked → BitVec 256 → Loop.Body) (P : Picked → BitVec 256 → Loop.Guard),
    (∀ v a, Loop.Implements ((plan sk step).step v a)
      (stream (initialState candidate .sign (sk, msg)) a) (P v a)) ∧
    (∀ v u, Pass (initialState candidate .sign (sk, msg)) u
        ((plan sk step).left v) ((plan sk step).right v) →
      Picked.At v u → ∀ t, Loaded (st10 u) t ((plan sk step).left v) ((plan sk step).right v) →
        ∀ a, P v a (done t a))

theorem candidate_termination {C : Nat} (hC : C < CYCLE_LIMIT)
    (hv : candidate.VerificationCycles C) (hs : ∀ sk msg, SignPremises sk msg) :
    candidate.Termination := by
  intro hash program input
  cases program with
  | keygen => exact candidate_keygen_cycles_lt input hash
  | sign =>
      obtain ⟨sk, msg⟩ := input
      obtain ⟨step, P, hatt, hg⟩ := hs sk msg
      exact sign_cycles_lt_of_attempts sk msg step P hatt hg hash
  | verify => exact lt_of_le_of_lt (hv hash input) hC

#print axioms candidate_termination
end Alias29.Images.Tree
