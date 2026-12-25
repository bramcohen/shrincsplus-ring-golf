import Uniform2752PaidBridge
import PaidRetry2752
import RetryHistoryPrices
import PaidSignAverage

/-! Section 3.3. The end fields of `PaidFacts2` for the 2,752 candidate.
`empty` and `stop` follow from `history_stop` (the value is `historyValue slots j`, a function of
the slot count only). `initial` is `initial_of_tree` for the loop `loopAt`, whose start state is
`([], fun _ => 0)` and whose value at the entry slot count is `value2752`; the signer's setup charge
is the hypothesis `upper`. Nothing here evaluates `2^25` or `2^119`. -/
namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- The continuation value of the history prices, as a function of the slot count only. -/
def histV (slots : ℕ) : ℕ → ℕ → St → ℝ := fun _ k _ => Alias29.SignRetry.PaidLoop.Allowance.historyValue slots k

theorem histV_empty (slots : ℕ) (k : ℕ) (st : St) : 1 ≤ histV slots 0 k st :=
  Alias29.SignRetry.PaidLoop.Allowance.history_stop slots k

theorem histV_stop (slots : ℕ) (n : ℕ) (st : St) : 1 ≤ histV slots n 0 st :=
  Alias29.SignRetry.PaidLoop.Allowance.history_stop slots 0

section Fields
variable {Out : Type} {s : MachineState} {m : Message} {D : Finset Query} {mark : Digest.Mark}
  {visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out)}

/-- `PaidFacts2.empty` at `V := histV slots`, on any ready state. -/
theorem empty_field (cj : RunJob s m D mark visit) (slots : ℕ) :
    ∀ k st (g : D → BitVec 256), (access2 cj).ready 0 k st g → 1 ≤ histV slots 0 k st :=
  fun k st _ _ => histV_empty slots k st

/-- `PaidFacts2.stop` at `V := histV slots`, on any ready state. -/
theorem stop_field (cj : RunJob s m D mark visit) (slots : ℕ) :
    ∀ n st (g : D → BitVec 256), (access2 cj).ready n 0 st g → 1 ≤ histV slots n 0 st :=
  fun n st _ _ => histV_stop slots n st

/-- With `ready_tape` and `paid` given, `PaidFacts2` for `histV`: only these two remain. -/
theorem paidFacts2_of (cj : RunJob s m D mark visit) (T : Tariff) (slots : ℕ)
    (ready_tape : ∀ n k fs (g : D → BitVec 256) (w w' : Fin (2^25) → BitVec 256),
      (∀ i : Fin (2^25), i.val < 2^25 - n → w i = w' i) → cj.ready n k fs (g, w) →
        cj.ready n k fs (g, w'))
    (paid : (access2 cj).Paid (loopAt T mark visit m s D) (histV slots)) :
    PaidFacts2 cj T (histV slots) :=
  ⟨ready_tape, empty_field cj slots, stop_field cj slots, paid⟩

end Fields

/-- The start value of `histV` at the entry slot count is `value2752`. -/
theorem histV_start (slots : ℕ) (st : St) :
    histV slots (2^25) slots st = Alias29.SignRetry.PaidLoop.value2752 :=
  Alias29.SignRetry.PaidLoop.Allowance.history_start slots

section Initial
open Alias29.U2752.Keygen
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
variable {Out : Type}

/-- `PrefixEvidence.initial` for `loopAt` and `histV`. `T m` is the tariff of message `m`, `u m` its
entry state; `upper` (the signer's setup charge is at most the keygen compression blocks plus the
four exit blocks) and `paid` (the keygen budget moment) are hypotheses. `T m` has a constant
`setup`, so `upper` must hold for every table `g`, i.e. `(T m).setup` below the minimum. -/
theorem initial_field {A : Type} {sub : Submission} {b : Budget} {d : Plan A} {sk : SecretKey}
    (path : Local sub b d sk) (fits : b.bound < CYCLE_LIMIT)
    (D : Finset Query) (covers : footprint (liftM (d.tree sk) : OracleComp World _) ⊆ D)
    (T : Message → Tariff) (mark : Digest.Mark) (u : Message → MachineState)
    (visit : Message → Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))
    (slots : ℕ)
    (upper : ∀ (m : Message) (g : D → BitVec 256),
      (T m).setup ≤ compBlocks (extend D ∅ g) (d.tree sk) + 4)
    (paid : sub.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER) :
    (𝔼 m : Message, 𝔼 g : D → BitVec 256,
      Alias29.U2752.PaidSign.initialPrice (loopAt (T m) mark (visit m) m (u m) D g)
        (histV slots) (2^25) slots) ≤ (2 : ℝ)^16 := by
  rw [path.moment_eq fits D covers, price_le_iff] at paid
  rw [← Fintype.expect_const (ι := Message) ((2 : ℝ)^16)]
  apply Finset.expect_le_expect
  intro m _
  have key := Alias29.SignRetry.PaidLoop.initial_of_keygen (X := D → BitVec 256)
    (fun _ => (T m).setup) (fun g => compBlocks (extend D ∅ g) (d.tree sk) + 3)
    (fun g => upper m g) paid
  refine le_of_eq_of_le ?_ key
  apply Finset.expect_congr rfl
  intro g _
  simp only [Alias29.U2752.PaidSign.initialPrice, loopAt, bridge2, histV_start]

end Initial

#print axioms histV_empty
#print axioms histV_stop
#print axioms empty_field
#print axioms stop_field
#print axioms paidFacts2_of
#print axioms histV_start
end
end Uniform2752.GiveUp
