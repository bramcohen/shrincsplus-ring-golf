import Uniform2752FreshFromQuotes

/-! DRAFT, not compiled (no toolchain). `fresh_of_quotes` without `FootMissesBase`.

FINDING. In `pointwise_of_quotes` (main, `Uniform2752FreshFromQuotes`) the base enters only through
`disjoint_lockedRun_of_failed`, to build the premise `Disjoint (foot p st) (lockedRun ..)` that
`RowsCover` asks. `lockedRun = base ∪ seed ∪ failed feet`, so that premise forces `foot p st` to miss
`base`. But `outside_fail` puts every non-message call of a run into `foot p st`, so a visit that reads
a row of the key event (which `inBase` puts in `base`) has `foot p st ∩ base ≠ ∅`: `FootMissesBase`
is then false. Rows in `base` are never redrawn (`Refresh.refresh` keeps the locked part), so they
need no disjointness; they are fixed data of the table, and the cover must treat them as such.

Here the premise of the rows is only about `foot p st \ base`; the fixed rows go into the cover
hypothesis `RowsCoverOff`, which is STRONGER than `RowsCover` (same conclusion, weaker premise), so
nothing is gained for free: the burden moves to the row bounds on a good-key table. -/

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

/-- In words: at every strongly ready table, the part of the footprint of a selected unused place
that is outside the base, at every stage, misses the footprint of every failed entry. -/
def FootAvoidsFailedOff (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ f ∈ fs, ∀ st : Stage, Disjoint (foot p st \ base) (foot f.1 f.2)

/-- In words: no query of the footprint of a selected unused place outside the base is the seed
query (a seed row inside the base is locked anyway). -/
def FootMissesSeedOff (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ st : Stage, ∀ d ∈ foot p st, d ∉ base → d.val ≠ seed s

/-- In words: the four-row cover, asked when only the part of the footprint outside the base misses
everything locked. Rows of the footprint inside the base are fixed by the table (not redrawn) and the
cover must account for them on a good-key table. This is the content of the row bounds; it is not
derived here, and it is stronger than `FreshQuotes.RowsCover` (weaker premise, same conclusion). -/
def RowsCoverOff (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      (∀ st : Stage, Disjoint (foot p st \ base) (lockedRun s base foot fs)) →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

variable {s mark visit}

/-- Off the base, disjointness from the failed feet and the seed gives disjointness from
`lockedRun` (the base part of `lockedRun` is excluded by the difference). -/
theorem disjoint_lockedRun_off_base {base : Set D} {foot : Digest.Place → Stage → Set D}
    {fs : History Digest.Place} {p : Digest.Place} {st : Stage}
    (hs : ∀ d ∈ foot p st, d ∉ base → d.val ≠ seed s)
    (hf : ∀ f ∈ fs, Disjoint (foot p st \ base) (foot f.1 f.2)) :
    Disjoint (foot p st \ base) (lockedRun s base foot fs) := by
  refine Set.disjoint_left.2 fun d hd hl => ?_
  unfold lockedRun at hl
  rcases hl with (hl | hl) | ⟨f, hf', hl⟩
  · exact hd.2 hl
  · exact hs d hd.1 hd.2 hl
  · exact Set.disjoint_left.1 (hf f hf') hd hl

/-- The old failed-feet condition gives the one off the base. -/
theorem FootAvoidsFailed.off {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (h : Avg2.FootAvoidsFailed s mark visit lost base foot) :
    FootAvoidsFailedOff s mark visit lost base foot :=
  fun n k fs x hr a p hp hu f hf st => (h n k fs x hr a p hp hu f hf st).mono_left Set.diff_subset

/-- The pointwise statement with no condition tying the footprint to the base. -/
theorem pointwise_of_weak {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (hfoot : FootAvoidsFailedOff s mark visit lost base foot)
    (hseed : FootMissesSeedOff s mark visit lost base foot)
    (rows : RowsCoverOff s mark visit lost base foot) :
    Avg2.FreshVisitPointwise s mark visit lost base foot := by
  intro n k fs x hr a p hp hu
  exact rows n k fs x hr a p hp hu fun st =>
    disjoint_lockedRun_off_base (hseed n k fs x hr a p hp hu st)
      (fun f hf => hfoot n k fs x hr a p hp hu f hf st)

/-- `FreshVisitAvg` at `FreshRetry.ceiling`, without `FootMissesBase`. -/
theorem fresh_of_weak {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D}
    (hfoot : FootAvoidsFailedOff s mark visit lost base foot)
    (hseed : FootMissesSeedOff s mark visit lost base foot)
    (rows : RowsCoverOff s mark visit lost base foot) :
    Avg2.FreshVisitAvg s mark visit lost base foot FreshRetry.ceiling :=
  Avg2.FreshVisitPointwise.avg (pointwise_of_weak hfoot hseed rows)

end

#print axioms disjoint_lockedRun_off_base
#print axioms FootAvoidsFailed.off
#print axioms pointwise_of_weak
#print axioms fresh_of_weak
end
end FreshQuotes2
end Uniform2752.GiveUp
