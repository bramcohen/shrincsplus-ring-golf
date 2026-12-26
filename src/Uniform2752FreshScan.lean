import Uniform2752FreshFromQuotes2

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FreshFromQuotes2` (`FootAvoidsFailedOff`, `RowsCoverOff`,
`disjoint_lockedRun_off_base`, `pointwise_of_weak`, `fresh_of_weak`) and `Uniform2752FreshFromQuotes`
(`FootMissesBase`, `FootMissesSeed`, `RowsCover`, `disjoint_lockedRun_of_failed`, via
`Uniform2752FreshVisitAvg2`).

Honest-side scan form W. `FootAvoidsFailed` is false for the natural foot (the carry leaf of layer
`l+1` is read before a failing stage and lies in the next stage's tree), so the whole foot
`foot p st` is replaced by the scan queries `scan p l`: the stage-`l` search queries at `p` (the node
queries one wire layer below and the offer queries, with that layer's place code).

Statements (the variable `scan : Digest.Place → Stage → Set D` is a plain argument, as `foot` is):
* `FootAvoidsScan`: at every `ReadyStrong` table, for `select = some p` and `p` unused, every scan
  set `scan p l` misses the foot `foot f.1 f.2` of every failed entry `f` (shape of
  `FootAvoidsFailed`).
* `ScanMissesBase`, `ScanMissesSeed`: `scan p l` misses `base` and contains no seed query (the
  scan analogues of `FootMissesBase`, `FootMissesSeed`).
* `RowsCoverScan`: `RowsCover` with the premise `∀ st, Disjoint (foot p st) (lockedRun ..)` replaced
  by `∀ l, Disjoint (scan p l) (lockedRun ..)`, same conclusion. A definition, NOT proved.
* `disjoint_lockedRun_of_scan`: scan disjoint from base, seed and failed feet gives
  `Disjoint (scan p l) (lockedRun ..)` (parallels `disjoint_lockedRun_of_failed`).
* `pointwise_of_scan`, `fresh_of_scan`: as `pointwise_of_quotes` / `fresh_of_quotes`; the conclusion
  is `FreshVisitPointwise`, resp. `FreshVisitAvg .. FreshRetry.ceiling`, so every consumer of
  `FreshVisitAvg` is unchanged.

Named hypotheses, with 5713 status:
(a) proved at K = 5713: none here.
(b) a statement still to be derived: `FootAvoidsScan` (true for the natural foot once "foot stops at
    its failing stage" holds: the foot of `f` contains scan queries only of stages of rank
    `<= rank f.2`; this needs a rank on `Stage` and goes in a later module), `ScanMissesBase`,
    `ScanMissesSeed`.
(c) open: `scan` itself (no image yet), `RowsCoverScan` (the row bound with the prefix data held
    fixed), and the seed condition on `scan` (`ScanMissesSeed`). The three are OPEN.

The hypotheses are jointly satisfiable: take `scan p l = ∅`, then every one holds trivially, and
`RowsCoverScan` reduces to the four-row cover with no premise.
-/

namespace Uniform2752.GiveUp
namespace FreshQuotes2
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

/-- In words: at every strongly ready table, the scan queries of a selected unused place, at every
stage, miss the foot of every failed entry. -/
def FootAvoidsScan (lost : OracleComp HashSpec Bool)
    (foot : Digest.Place → Stage → Set D) (scan : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ f ∈ fs, ∀ l : Stage, Disjoint (scan p l) (foot f.1 f.2)

/-- In words: at every strongly ready table, the scan queries of a selected unused place, at every
stage, do not meet the base set. -/
def ScanMissesBase (lost : OracleComp HashSpec Bool) (base : Set D)
    (scan : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ l : Stage, Disjoint (scan p l) base

/-- In words: at every strongly ready table, no scan query of a selected unused place, at any
stage, is the seed query. -/
def ScanMissesSeed (lost : OracleComp HashSpec Bool)
    (scan : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ l : Stage, ∀ d ∈ scan p l, d.val ≠ seed s

/-- In words: the four-row cover, asked when only the scan queries of the selected place, at every
stage, miss everything locked by the run. This is the new obligation (the row bound with the prefix
data held fixed); it is not derived here. Same conclusion as `FreshQuotes.RowsCover`. -/
def RowsCoverScan (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) (scan : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      (∀ l : Stage, Disjoint (scan p l) (lockedRun s base foot fs)) →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s mark visit}

/-- Scan queries missing the base, the seed query and the failed feet miss `lockedRun`. -/
theorem disjoint_lockedRun_of_scan {base : Set D} {foot : Digest.Place → Stage → Set D}
    {scan : Digest.Place → Stage → Set D}
    {fs : History Digest.Place} {p : Digest.Place} {l : Stage}
    (hb : Disjoint (scan p l) base) (hs : ∀ d ∈ scan p l, d.val ≠ seed s)
    (hf : ∀ f ∈ fs, Disjoint (scan p l) (foot f.1 f.2)) :
    Disjoint (scan p l) (lockedRun s base foot fs) := by
  refine Set.disjoint_left.2 fun d hd hl => ?_
  unfold lockedRun at hl
  rcases hl with (hl | hl) | ⟨f, hf', hl⟩
  · exact Set.disjoint_left.1 hb hd hl
  · exact hs d hd hl
  · exact Set.disjoint_left.1 (hf f hf') hd hl

/-- The pointwise statement from the scan hypotheses. -/
theorem pointwise_of_scan {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {scan : Digest.Place → Stage → Set D}
    (hfoot : FootAvoidsScan s mark visit lost foot scan)
    (hbase : ScanMissesBase s mark visit lost base scan)
    (hseed : ScanMissesSeed s mark visit lost scan)
    (rows : RowsCoverScan s mark visit lost base foot scan) :
    Avg2.FreshVisitPointwise s mark visit lost base foot := by
  intro n k fs x hr a p hp hu
  exact rows n k fs x hr a p hp hu fun l =>
    disjoint_lockedRun_of_scan (hbase n k fs x hr a p hp hu l)
      (hseed n k fs x hr a p hp hu l)
      (fun f hf => hfoot n k fs x hr a p hp hu f hf l)

/-- `FreshVisitAvg` at `FreshRetry.ceiling`, from the scan hypotheses. -/
theorem fresh_of_scan {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {scan : Digest.Place → Stage → Set D}
    (hfoot : FootAvoidsScan s mark visit lost foot scan)
    (hbase : ScanMissesBase s mark visit lost base scan)
    (hseed : ScanMissesSeed s mark visit lost scan)
    (rows : RowsCoverScan s mark visit lost base foot scan) :
    Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling :=
  Avg2.FreshVisitPointwise.avg (pointwise_of_scan hfoot hbase hseed rows)

end

#print axioms disjoint_lockedRun_of_scan
#print axioms pointwise_of_scan
#print axioms fresh_of_scan
end
end FreshQuotes2
end Uniform2752.GiveUp
