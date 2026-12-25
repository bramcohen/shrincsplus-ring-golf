import Uniform2752FreshVisitAvg2
import Uniform2752PaidFromAvg

/-! DRAFT, not compiled (no toolchain). `FreshVisitAvg` at `FreshRetry.ceiling` from footprint facts.

HONEST FINDING. The three price quotes (`Prices` of the joint loop, the `cost` argument of
`paid_of_rates_tight_avg`; `Uniform2752PriceTables` holds only numbers) do not enter `FreshVisitAvg`:
the average is about the retry of the comparison frame, the quotes are about the cost of a visit.
They enter only the paid chain, so `paid_of_quotes` below takes them (in the exact form of
`paid_of_rates_tight_avg`) next to the average this file produces.

WHAT IS PROVED (from main): `FreshVisitPointwise.avg` (frame_le, acceptance_le, reuse_le, selected)
and `disjoint_lockedRun_of_failed`. `fresh_of_quotes` turns `FootAvoidsFailed` plus three named
hypotheses into the pointwise statement and so into `FreshVisitAvg .. FreshRetry.ceiling`.

WHAT STAYS A HYPOTHESIS: `FootAvoidsFailed`; `FootMissesBase`; `FootMissesSeed`; `RowsCover`
(the construction of a `FreshRetry.Visit`, the four rows, from disjointness); and, in the paid
corollary, `cost`, `first`, `loaded`, `family`, `hlocked`, `hready`. -/

namespace Uniform2752.GiveUp
namespace FreshQuotes
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] footprint seed message index stream msg

section
variable {Out : Type} (s : MachineState) {D : Finset Query} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- In words: at every strongly ready table, the footprint of a selected unused place, at every
stage, does not meet the base set. -/
def FootMissesBase (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ st : Stage, Disjoint (foot p st) base

/-- In words: at every strongly ready table, no query in the footprint of a selected unused place,
at any stage, is the seed query. -/
def FootMissesSeed (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ st : Stage, ∀ d ∈ foot p st, d.val ≠ seed s

/-- In words: the four-row cover. At a strongly ready table, for a selected unused place whose
footprint, at every stage, misses everything locked by the run, the failures of the retry of the
comparison frame (over the redraw) are covered by one `FreshRetry.Visit`, whose failure
probability is at most `sumShare`. This is the content of the row bounds (`FreshRetryRows`); it is
not derived here. -/
def RowsCover (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      (∀ st : Stage, Disjoint (foot p st) (lockedRun s base foot fs)) →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s mark visit}

/-- The pointwise statement from the four named footprint and row hypotheses. -/
theorem pointwise_of_quotes {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (hfoot : Avg2.FootAvoidsFailed s mark visit lost base foot)
    (hbase : FootMissesBase s mark visit lost base foot)
    (hseed : FootMissesSeed s mark visit lost base foot)
    (rows : RowsCover s mark visit lost base foot) :
    Avg2.FreshVisitPointwise s mark visit lost base foot := by
  intro n k fs x hr a p hp hu
  exact rows n k fs x hr a p hp hu fun st =>
    Avg2.disjoint_lockedRun_of_failed (hbase n k fs x hr a p hp hu st)
      (hseed n k fs x hr a p hp hu st)
      (fun f hf => hfoot n k fs x hr a p hp hu f hf st)

/-- `FreshVisitAvg` at `FreshRetry.ceiling`, from the named hypotheses (see the header). -/
theorem fresh_of_quotes {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (hfoot : Avg2.FootAvoidsFailed s mark visit lost base foot)
    (hbase : FootMissesBase s mark visit lost base foot)
    (hseed : FootMissesSeed s mark visit lost base foot)
    (rows : RowsCover s mark visit lost base foot) :
    Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling :=
  Avg2.FreshVisitPointwise.avg (pointwise_of_quotes hfoot hbase hseed rows)

variable {m : Message}

/-- The paid chain with the average produced here: the price quote `cost` and `first` as in
`paid_of_rates_tight_avg`. -/
theorem paid_of_quotes {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (cj : Avg2.RunJobAvg s m D mark visit) (T : Tariff) (slots : ℕ)
    (hslots : 26 ≤ slots) (loaded : Loaded s m)
    (family : ∀ h : Hash, Uniform2752.Loop.VisitReads (job mark visit) s (2^25) h)
    (first : ∀ n (st : St) (g : D → BitVec 256),
      (access2Avg cj).ready (n+1) slots st g → st.1 = [])
    (cost : ∀ n k (st : St) (g : D → BitVec 256), (access2Avg cj).ready (n+1) (k+1) st g →
      (Alias29.SignRetry.PaidLoop.Access.joint (loopAt T mark visit m s D) (refreshGAvg cj) g).Prices
        n k st ((Alias29.SignRetry.PaidLoop.Allowance.strictOffers : ℝ) *
          blockRate BUDGET_SIGN ^ 3021005) (blockRate BUDGET_SIGN ^ 2500000))
    (hlocked : ∀ fs, cj.locked fs = lockedRun s base foot fs)
    (hready : ∀ n k fs x, cj.ready n k fs x →
      ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false) n k fs x)
    (hfoot : Avg2.FootAvoidsFailed s mark visit lost base foot)
    (hbase : FootMissesBase s mark visit lost base foot)
    (hseed : FootMissesSeed s mark visit lost base foot)
    (rows : RowsCover s mark visit lost base foot) :
    (access2Avg cj).Paid (loopAt T mark visit m s D) (histV slots) :=
  paid_of_rates_tight_avg cj T slots hslots loaded family first cost hlocked hready
    (fresh_of_quotes hfoot hbase hseed rows)

end

#print axioms pointwise_of_quotes
#print axioms fresh_of_quotes
#print axioms paid_of_quotes
end
end FreshQuotes
end Uniform2752.GiveUp
