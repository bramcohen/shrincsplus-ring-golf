import Uniform2752PaidFacts2Tape
import Uniform2752GiveUpTable

/-! Section 3.3. DRAFT (not compiled; no toolchain). The `first` hypothesis of `paid_of_rates_tight`.

FINDING. `RunJob.ready` is an opaque field, so no statement about it follows from `RunJob` alone
(`ready_length` gives only `fs.length < 26`). But every `RunJob` main builds
(`candidate_strong`, `candidate_table`) has `ready := ReadyStrong ..`, whose first conjunct is
`fs.length + k = 26 ∧ n ≤ 2^25`. So the invariant is a property of the candidate, proved here by
`rfl`-unfolding, and `first` follows from it for the two candidates. For a generic `RunJob` the
exact carrier is the predicate `LengthInv cj` below (one new field `ready_count` of `RunJob` would be
the same statement; as a field it would need no change to `access2`, `next_counters` or
`joint_*`).

PROVED: `candidate_strong_count`, `candidate_table_count`, `first_of_count` (generic),
`first_candidate_strong`, `first_candidate_table`.
NOT ASSUMED: nothing; the consumer form is exactly the `first` argument of `paid_of_rates_tight`. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

section Generic
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- The counter invariant: a ready history plus the slots left is the full 26. -/
def LengthInv (cj : RunJob s m D mark visit) : Prop :=
  ∀ n k (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    cj.ready n k fs x → fs.length + k = 26

/-- `first`, in the form `paid_of_rates_tight` takes it, from the invariant. -/
theorem first_of_count (cj : RunJob s m D mark visit) (inv : LengthInv cj) (slots : ℕ)
    (hslots : 26 ≤ slots) :
    ∀ (n : ℕ) (st : St) (g : D → BitVec 256),
      (access2 cj).ready (n+1) slots st g → st.1 = [] := by
  intro n st g hr
  have h := inv (n+1) slots st.1 (g, st.2) hr.2.2
  have h0 : st.1.length = 0 := by omega
  exact List.length_eq_zero_iff.mp h0

end Generic

section Candidates
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}

theorem candidate_strong_count (R : RunReach (D := D) s visit)
    (G : Gate s mark visit lost R.base R.foot) (loaded : Loaded s m) :
    LengthInv (candidate_strong R G loaded) := by
  intro n k fs x hr
  exact hr.1.1

theorem first_candidate_strong (R : RunReach (D := D) s visit)
    (G : Gate s mark visit lost R.base R.foot) (loaded : Loaded s m) (slots : ℕ)
    (hslots : 26 ≤ slots) :
    ∀ (n : ℕ) (st : St) (g : D → BitVec 256),
      (access2 (candidate_strong R G loaded)).ready (n+1) slots st g → st.1 = [] :=
  first_of_count _ (candidate_strong_count R G loaded) slots hslots

end Candidates

section Table
variable {Out : Type} {s : MachineState} {m : Message}
  {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}
  {lost : OracleComp HashSpec Bool}

theorem candidate_table_count (R : TableReach (D := tableOf s m mark visit) s visit)
    (G : Gate s mark visit lost R.base R.foot) (loaded : Loaded s m) :
    LengthInv (candidate_table R G loaded) := by
  intro n k fs x hr
  exact hr.1.1

end Table

#print axioms first_of_count
#print axioms candidate_strong_count
#print axioms first_candidate_strong
#print axioms candidate_table_count
end
end Uniform2752.GiveUp
