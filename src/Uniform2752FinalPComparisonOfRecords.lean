import Uniform2754TransportBottomDriverOuterPhysicalKeptComparison
import Uniform2752FinalPAveraged

/-!
Statement and proofs; built by the lead before landing.

Statement first. Adapted from `calibratedKept` (Uniform2754TransportBottomDriverOuterPhysicalKeptComparison.lean, on main), the step of the 2,754 global route that produces
`Comparison` from the retained records `retainedRecords fail p Q x a` (`fundedGlobal21`, Uniform2754FinalGlobal21 96-109, applies the same two rewrites of the record's game to
`postedMasked` and `Wide.Scan2754.game` and the same `(A k).pays`). The new `comparison_of_records` is the scan-point (P) twin: the conclusion is
`Strong2754P.Comparison P fail (law (coinLaw ξ fail p) Q) (fun k j => vP k j.1.1) (driver Q (families Q (retainedRecords fail p Q x a))) (fun _ _ => 0) Q amount gap`
(`main`, `rare`, `other` of Uniform2752FinalPAveraged), for a P-valued input `vP : K → E × FibTab → Wide.Scan2754P.Input P`.
Kept from `calibratedKept` (hypotheses and proof): `env : forall k h, Fresh.Kept.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h`, `debit`, `other`; the proof (`pass`,
`Fresh.Kept.account`, `(A k).pays`, the two game rewrites, `pow_zero`/`sub_self` for the rare branch with `n = 0`).
Changed: (1) the two game rewrites `(p k e.1).main_game` and `(p k e.1).rare_game` (which give the 2,754 games `postedMasked (basisValue ..)` and `Wide.Scan2754.game (Wide.data h) (basisValue ..)`
because `Physical.Basis` is not P-indexed) are replaced by the two hypotheses
`mainGame : forall k (h : strong (fail k)) e, (retainedRecords ..  k).game e = (Strong2754P.postedMasked P (vP k e) (fail k) h).game` and
`rareGame : forall k (ns : ¬strong (fail k)) (h : usable (fail k)) e, (retainedRecords .. k).game e = Wide.Scan2754P.game P (Wide.data h) (vP k e)`;
(2) `Strong2754.mainCost`, `rareCost`, `quote`, `Comparison` become the `Strong2754P` ones (same bodies, `Strong2754P.quote` is `Strong2754.quote` with the P game).
Which hypotheses of `fundedGlobal21` it keeps: the record data (`env`, `debit`, `other`) and the two game identities; it does NOT take `ledger`, `strongSchedule`, `weakSchedule`, `mixed_horizon`,
`global`/`ideal`/`okRun`, or the installed-service data: those stay in the consumers.
Open inputs: `mainGame` and `rareGame` (status (c): they say the retained records are the P-posted game at the P-input `vP`, which needs a P-indexed `Physical.Basis` or an explicit
identification; on the 2,754 route they are `main_game`/`rare_game`), and `env`, `debit`, `other` as in `calibratedKept`. Joint satisfiability: with `vP k e := ` the 2,754 value reindexed by `P`
when the two games coincide.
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
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, (Fresh.plan (x k) e).Retained ((p k e.1).scene (fail k)).game r H)
variable (amount gap raw : K → ℝ≥0∞) (b : K → ℚ)

theorem comparison_of_records (P : _root_.Alias29.U2754.DigestP.Point)
    (vP : K → E × FibTab → Wide.Scan2754P.Input P)
    (mainGame : ∀ k (h : strong (fail k)) e,
      (retainedRecords fail p Q x a k).game e = (Strong2754P.postedMasked P (vP k e) (fail k) h).game)
    (rareGame : ∀ k (ns : ¬strong (fail k)) (h : usable (fail k)) e,
      (retainedRecords fail p Q x a k).game e = Wide.Scan2754P.game P (Wide.data h) (vP k e))
    (env : ∀ k h, Fresh.Kept.Environment (ξ k) (p k) (fail k) (x k) (a k) (amount k) (raw k) (b k) h)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (Fresh.retryShare Q (b k) : ℝ) + raw k ≤ gap k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Strong2754P.Comparison P fail (law (coinLaw ξ fail p) Q) (fun k j => vP k j.1.1)
      (driver Q (families Q (retainedRecords fail p Q x a))) (fun _ _ => 0) Q amount gap := by
  let A := retainedRecords fail p Q x a
  let μ := coinLaw ξ fail p
  have pass (k : K) (ok : usable (fail k)) (z : ℚ) (c : (A k).audit.amount (μ k) ≤ z + (A k).actual (μ k)) :
      amount k ≤ ENNReal.ofReal (z:ℝ) + gap k := by
    obtain ⟨dc,side⟩ := Fresh.Kept.account (ξ k) (p k) (fail k) (x k) (a k) (env k ok)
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
    have eq : (A k).game = (fun e => (Strong2754P.postedMasked P (vP k e) (fail k) h).game) :=
      funext fun e => mainGame k h e
    rw [eq] at quote
    exact quote
  intro w k ns h
  apply pass k h
  simp only [Strong2754P.rareCost,pow_zero,sub_self,add_zero]
  have quote := (A k).pays (μ k) (2^40) w (.inl rfl)
  have eq : (A k).game = (fun e => Wide.Scan2754P.game P (Wide.data h) (vP k e)) :=
    funext fun e => rareGame k ns h e
  rw [eq] at quote
  exact quote
#print axioms comparison_of_records
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
