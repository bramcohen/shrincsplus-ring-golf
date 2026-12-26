import Uniform2752FinalPOuterKeptP
import Uniform2752FinalPComparisonOfRecords

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-indexed version of `comparison_of_records` (Uniform2752FinalPComparisonOfRecords, on main) with the two game hypotheses CLOSED. The records are built over `p : K -> E -> Physical.BasisP P`
(Uniform2752FinalPOuterTierP, on main): `retainedRecordsP fail p Q x a k := Fresh.Kept.bookP P (p k) (fail k) (x k) (a k)`, `coinLawP ξ fail p k := Fresh.Kept.outerLawP (ξ k) P (p k) (fail k)`, with
`a : forall k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H` (the scene is `BasisP.scene`). The conclusion is
`Strong2754P.Comparison P fail (law (coinLawP ξ P fail p) Q) (fun k j => (p k j.1.1.1).value) (driver Q (families Q (retainedRecordsP P fail p Q x a))) (fun _ _ => 0) Q amount gap`,
i.e. the scan input at `(k, e)` is `(p k e.1).value`, the P-line input of the basis. `mainGame` and `rareGame` are not hypotheses: they are `BasisP.main_game` and `BasisP.rare_game`.
Remaining hypotheses: `env : forall k h, Fresh.Kept.EnvironmentP (ξ k) P (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h` (fields `g nf rawLaw cover retry` of Uniform2752FinalPOuterKeptP; `retry` is the retry-loss bound, status (c)),
`debit : forall k, usable (fail k) -> ENNReal.ofReal (Fresh.retryShare Q (b k)) + raw k <= gap k`, `other : forall k, not usable (fail k) -> amount k <= 1` (as `comparison_of_records`).
Adapted from `comparison_of_records` (on main); changes: `Physical.Basis` -> `Physical.BasisP P`, `Fresh.Kept.book/account/Environment` -> `bookP/accountP/EnvironmentP`, the two game hypotheses are replaced by `BasisP.main_game`/`BasisP.rare_game` and the input is `(p k e.1).value`.
Joint satisfiability: as `calibratedKept`; `env` is the landed record data with `retry` in place of `other pos rest due`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
variable {K E : Type} [Fintype E] (P : _root_.Alias29.U2754.DigestP.Point) (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.BasisP P) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
variable (amount gap raw : K → ℝ≥0∞) (b : K → ℚ)

def retainedRecordsP (k : K) :=
  Fresh.Kept.bookP P (p k) (fail k) (x k) (a k)
def coinLawP (k : K) :=
  Fresh.Kept.outerLawP (ξ k) P (p k) (fail k)

theorem comparison_of_recordsPP
    (env : ∀ k h, Fresh.Kept.EnvironmentP (ξ k) P (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (law (coinLawP P ξ fail p) Q) (fun k j => (p k j.1.1.1).value)
      (driver Q (families Q (retainedRecordsP P fail p Q x a))) (fun _ _ => 0) Q amount gap := by
  let A := retainedRecordsP P fail p Q x a
  let μ := coinLawP P ξ fail p
  have pass (k : K) (ok : usable (fail k)) (z : ℚ) (c : (A k).audit.amount (μ k) ≤ z + (A k).actual (μ k)) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + gap k := by
    obtain ⟨dc,side⟩ := Fresh.Kept.accountP (ξ k) P (p k) (fail k) (x k) (a k) (env k ok)
    have t : (A k).audit.amount (μ k) ≤ z + Fresh.retryShare Q (b k) :=
      c.trans (add_le_add le_rfl side)
    refine dc.trans ?_
    have u := ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr t :
      ((A k).audit.amount (μ k):ℝ) ≤ ((z + Fresh.retryShare Q (b k):ℚ):ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k ok)
  refine ⟨?_,?_,other⟩
  · intro L hl w k h
    have ok : usable (fail k) := by unfold strong at h; unfold usable; omega
    apply pass k ok
    have quote := (A k).pays (μ k) L w hl
    have eq : (A k).game = (fun e => (Strong2754P.postedMasked P (p k e.1).value (fail k) h).game) :=
      funext fun e => (p k e.1).main_game _ h
    rw [eq] at quote
    exact quote
  intro w k ns h
  apply pass k h
  simp only [Strong2754P.rareCost,pow_zero,sub_self,add_zero]
  have quote := (A k).pays (μ k) (2^40) w (.inl rfl)
  have eq : (A k).game = (fun e => Wide.Scan2754P.game P (Wide.data h) (p k e.1).value) :=
    funext fun e => (p k e.1).rare_game _ ns h
  rw [eq] at quote
  exact quote
#print axioms comparison_of_recordsP
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
