import Uniform2752GiveUpReady

/-! Statement only; built in isolation before landing. Draft for the fresh-place failure in the give-up
leaf, beside `Uniform2752GiveUpReady`. Nothing of the outside contributor's chain is edited.

* `FreshVisitAvg` (option b): at every strongly ready table `x`, the probability over the fresh
  input `(a, w)` (digest `a : BitVec 256`, redraw `w : D → BitVec 256`, both uniform) that the
  comparison frame retries is at most `rate`. `rate : ℚ` is a PARAMETER (the computed average retry
  rate is about 2.4e-11 to 2.6e-11; that number is not a Lean fact here).
* `FootAvoidsLocked` (option a): the footprint of every selected unused place, at every stage,
  avoids the locked coordinates `lockedRun s base foot fs`.
* `FreshVisitPointwise`: the current `Gate.fresh_visit`, restated as a Prop for comparison.

Why the pointwise form fails. A stage of a visit READS coordinates that the failed runs of `fs`
have locked, so on tables where such a shared coordinate is bad the fresh place fails for every
redraw `w`: the failure is deterministic, no `FreshRetry.Visit` covers it, and those tables have
positive probability. The pointwise ceiling is `sumShare < 1.83e-12` per selected place, while the
average retry rate is 2.4e-11, which is larger; an average of values bounded by `sumShare` cannot
exceed `sumShare`, so the two numbers cannot both describe the same pointwise event. Option (b)
asks only the average, which is what the rates need; option (a) removes the cause but needs the
footprint to depend on the failure stage and to exclude read coordinates.

GAPS (honest): (1) from `FootAvoidsLocked` to `FreshVisitPointwise` one must BUILD a
`FreshRetry.Visit`, which nobody has constructed; not claimed. (2) from `FreshVisitAvg` to what
`Access.limitBy` / `Access.estimate` consume is not checked here. (3) `FreshVisitAvg` is not
implied by `FreshVisitPointwise` with `rate := sumShare` without the sum over `a`; the lemma below
is only monotonicity in `rate`. -/

namespace Uniform2752.GiveUp
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (Job History nonce baseOf nonce_index Loaded)
open ShrincsGolfCandidate.Match
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

section
variable {Out : Type} (s : MachineState) {D : Finset Query} (mark : Digest.Mark)
  (visit : Salt → BitVec 256 → Digest.Place → OracleComp HashSpec (Stage ⊕ Out))

/-- Current `Gate.fresh_visit`: pointwise in `(a, w)`, for a fixed selected unused place. -/
def FreshVisitPointwise (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∃ v : FreshRetry.Visit (D → BitVec 256), ∀ w : D → BitVec 256,
        retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x (a, w)) = 1 →
          v.fails w

/-- Option (b): the retry of the comparison frame, averaged over the digest `a` AND the redraw `w`
(uniform on `BitVec 256 × (D → BitVec 256)`), is at most `rate`, at every strongly ready table. -/
def FreshVisitAvg (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) (rate : ℚ) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    pr (fun o : BitVec 256 × (D → BitVec 256) =>
      retried (Refresh.frame (job mark visit) s n fs (lockedRun s base foot fs) x o) = 1)
      ≤ (rate : ℝ)

/-- Option (a): at every strongly ready table, every selected unused place has, at every stage, a
footprint disjoint from the locked coordinates. -/
def FootAvoidsLocked (lost : OracleComp HashSpec Bool) (base : Set D)
    (foot : Digest.Place → Stage → Set D) : Prop :=
  ∀ (n k : ℕ) (fs : History Digest.Place) (x : RetryPrefix.Env D (2^25)),
    ReadyStrong s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, Digest.select mark fs a = some p → ¬ Digest.used fs p →
      ∀ st : Stage, Disjoint (foot p st) (lockedRun s base foot fs)

/-- A larger rate is weaker. -/
theorem FreshVisitAvg.mono {lost : OracleComp HashSpec Bool} {base : Set D}
    {foot : Digest.Place → Stage → Set D} {r r' : ℚ} (h : FreshVisitAvg s mark visit lost base foot r)
    (hr : r ≤ r') : FreshVisitAvg s mark visit lost base foot r' :=
  fun n k fs x hx => (h n k fs x hx).trans (by exact_mod_cast hr)

end
end
end Uniform2752.GiveUp
