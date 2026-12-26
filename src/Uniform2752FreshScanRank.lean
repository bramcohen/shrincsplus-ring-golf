import Uniform2752FreshScan

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FreshScan` (same namespace, `open`s, section `variable`s, and the shape of
`FootAvoidsScan`). No old counterpart: new work.

Honest-side scan form W, module 2. It gives the condition that makes `FootAvoidsScan` true: a rank
on stages, a footprint that holds scan queries only of stages up to its failing stage, and a scan
set that is position-disjoint from the footprints of the places it does not collide with.

Statements (`rank : Stage → ℕ` is a plain argument, as `foot` and `scan` are):
* `FootStops lost foot scan rank`: at every `ReadyStrong` table, for every failed entry `f ∈ fs`,
  every place `p` and stage `l`, if `scan p l` meets `foot f.1 f.2` then `rank l ≤ rank f.2` (the
  footprint of `f` holds scan queries only of stages up to its failing stage). OPEN, a definition.
* `ScanExcluded lost foot scan rank`: at every `ReadyStrong` table, for `select = some p` and `p`
  unused, every `f ∈ fs` and every `l` with `rank l ≤ rank f.2`: `Disjoint (scan p l) (foot f.1 f.2)`.
  Stated as a definition (shape of `FootAvoidsScan`).
* `ScanApart foot scan rank` (the position condition): for places `q`, `p` with `p.2 ≠ q.2` (not
  used by `q`) and `¬ excludes (q, st) p` (not blocked by `q`), every `l` with `rank l ≤ rank st`
  has `Disjoint (scan p l) (foot q st)`. It mentions no table, no `fs`, no `select`: a fact about
  positions only. OPEN, a definition.
* `scanExcluded_of_apart`: `ScanApart → ScanExcluded`. PROVED. `select = some p` gives
  `¬ blocked fs p` (`Digest.select_iff`), hence `¬ excludes f p` for every `f ∈ fs`; `¬ used fs p`
  gives `p.2 ≠ f.1.2` for every `f ∈ fs`. These are exactly the blocked/used case split of the
  auditor reading; the rest (what `blocked` and `used` mean for the images of `scan` and `foot`) is
  the content of `ScanApart` and is not derivable from the definitions of `select`, `used`,
  `blocked`, `excludes`, which constrain only the place coordinates, not the query sets.
* `footAvoidsScan_of_stops`: `FootStops → ScanExcluded → FootAvoidsScan`, by the case split on
  `rank l ≤ rank f.2` (if so: `ScanExcluded`; if not: the contrapositive of `FootStops` gives an
  empty intersection).
* `footAvoidsScan_of_apart`: `FootStops → ScanApart → FootAvoidsScan`, the composite.

Named hypotheses, with 5713 status:
(a) proved at K = 5713: none here.
(b) a statement still to be derived: `FootStops` (once `rank` is fixed: the foot of `f` reads scan
    queries only at stages up to its failing stage; it needs the concrete `foot` and `scan`),
    `ScanApart` (the position condition: needs the concrete `scan` and `foot` images; item
    `ScanExcluded` above is proved from it).
(c) open: `rank` itself (no choice yet; it must make `FootStops` true for the natural foot), and
    `scan` (no image yet, as in `Uniform2752FreshScan`). Both are OPEN.

The hypotheses are jointly satisfiable: take `rank := fun _ => 0` and `scan p l = ∅`, then
`FootStops` (empty intersection) and `ScanApart` (empty disjoint set) hold trivially.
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

/-- In words: at every strongly ready table, if the scan queries of some place at some stage meet
the foot of a failed entry, then that stage has rank at most the failing stage of the entry. -/
def FootStops (lost : OracleComp HashSpec Bool)
    (foot : Digest.Place → Stage → Set D) (scan : Digest.Place → Stage → Set D)
    (rank : Stage → ℕ) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ f ∈ fs, ∀ (p : Digest.Place) (l : Stage),
      (scan p l ∩ foot f.1 f.2).Nonempty → rank l ≤ rank f.2

/-- In words: at every strongly ready table, for a selected unused place, the scan queries at every
stage of rank at most the failing stage of a failed entry miss the foot of that entry. -/
def ScanExcluded (lost : OracleComp HashSpec Bool)
    (foot : Digest.Place → Stage → Set D) (scan : Digest.Place → Stage → Set D)
    (rank : Stage → ℕ) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ f ∈ fs, ∀ l : Stage, rank l ≤ rank f.2 → Disjoint (scan p l) (foot f.1 f.2)

variable {s mark visit}

/-- In words: the position condition. A place that does not share the last coordinate with `q` and
is not excluded by `(q, st)` has scan queries, at every stage of rank at most `rank st`, disjoint
from the foot of `(q, st)`. A statement about positions only; no table. -/
def ScanApart (foot : Digest.Place → Stage → Set D) (scan : Digest.Place → Stage → Set D)
    (rank : Stage → ℕ) : Prop :=
  ∀ (q p : Digest.Place) (st l : Stage), p.2 ≠ q.2 → ¬ Digest.excludes (q, st) p →
    rank l ≤ rank st → Disjoint (scan p l) (foot q st)

/-- The position condition gives `ScanExcluded`: a selected unused place is not blocked and not
used. -/
theorem scanExcluded_of_apart {lost : OracleComp HashSpec Bool}
    {foot : Digest.Place → Stage → Set D} {scan : Digest.Place → Stage → Set D}
    {rank : Stage → ℕ} (hA : ScanApart foot scan rank) :
    ScanExcluded s mark visit lost foot scan rank := by
  intro n k fs x hr a p hp hu f hf l hl
  have hb : ¬ Digest.blocked fs p := ((Digest.select_iff mark fs a p).1 hp).2
  have hex : ¬ Digest.excludes f p := fun h => hb ⟨f, hf, h⟩
  have hne : p.2 ≠ f.1.2 := fun h => hu ⟨f, hf, h⟩
  exact hA f.1 p f.2 l hne hex hl

/-- The footprint stops at its failing stage and the scan is excluded below it: the scan misses
the foot of every failed entry. -/
theorem footAvoidsScan_of_stops {lost : OracleComp HashSpec Bool}
    {foot : Digest.Place → Stage → Set D} {scan : Digest.Place → Stage → Set D}
    {rank : Stage → ℕ}
    (hstop : FootStops s mark visit lost foot scan rank)
    (hex : ScanExcluded s mark visit lost foot scan rank) :
    FootAvoidsScan s mark visit lost foot scan := by
  intro n k fs x hr a p hp hu f hf l
  by_cases h : rank l ≤ rank f.2
  · exact hex n k fs x hr a p hp hu f hf l h
  · refine Set.disjoint_iff_inter_eq_empty.2 ?_
    refine Set.not_nonempty_iff_eq_empty.1 fun hne => h ?_
    exact hstop n k fs x hr f hf p l hne

/-- The composite: `FootStops` and the position condition give `FootAvoidsScan`. -/
theorem footAvoidsScan_of_apart {lost : OracleComp HashSpec Bool}
    {foot : Digest.Place → Stage → Set D} {scan : Digest.Place → Stage → Set D}
    {rank : Stage → ℕ}
    (hstop : FootStops s mark visit lost foot scan rank)
    (hA : ScanApart foot scan rank) :
    FootAvoidsScan s mark visit lost foot scan :=
  footAvoidsScan_of_stops hstop (scanExcluded_of_apart hA)

end

#print axioms scanExcluded_of_apart
#print axioms footAvoidsScan_of_stops
#print axioms footAvoidsScan_of_apart
end
end FreshQuotes2
end Uniform2752.GiveUp
