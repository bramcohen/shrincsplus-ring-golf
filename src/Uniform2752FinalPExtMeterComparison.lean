import Uniform2752FinalPExtMeterAudit
import Uniform2752FinalPOuterTierP
import Uniform2752FinalPAveraged

/-!
Statement and proofs; built by the lead before landing.

Statement first. Module M4e of the comparison build plan (A38), lane IA: the `Comparison P` twin of `OuterMeterComparison.compare` at an arbitrary scan point `P`, over the extended audits `AuditX Mem E I Q`
(Uniform2752FinalPExtMeterAudit). `comparison_of_auditP`: given `decomp` and `debit` (for usable keys), `rated` (for every permitted `L` and usable key: `(a k).rated (fun e => ((p k e).scene (fail k)).game) L` and
`(a k).fee (xi k) <= side k`) and `other` (unusable keys have `amount <= 1`), the conclusion is `Comparison P fail (fun k => coins (xi k) Q) (fun k j => (p k j.1.1).value) (fun k => (a k).driver) (fun _ _ => 0) Q amount gap`.
Adapted from `OuterMeterComparison.compare` (the `pass` step and the two `covered` cases) and `Strong2754P.Comparison`; changes against the proposal: `a : K -> AuditX Mem E I Q` (the landed `Audit` carries the flat engine);
`strong -> usable` is the cardinality comparison `82 <= 145`, `2 <= 12`, `0 <= 5`; the games are rewritten by `BasisP.main_game` and `BasisP.rare_game`; the rare case takes `L = 2^40` (permitted) and `n = 0`, so
`1 - tries^0 = 0` and `rareCost` is the quote alone.
Status of the inputs: `decomp`, `debit`, `rated`, `other` are the records data, status (c) (they are the hypotheses of the landed `compare` with `usable` guards). Joint satisfiability: as for the landed `compare`.
-/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open Final2754
open Final2754P.Interval
open Short2755.Primary.RootGame.Alias29.External.Strong2754
open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (AuditX)

theorem comparison_of_auditP {K E I Mem : Type} [Fintype E] [Fintype I]
    (P : _root_.Alias29.U2754.DigestP.Point) (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.BasisP P) (Q : ℕ) (a : K → AuditX Mem E I Q)
    (amount gap raw : K → ℝ≥0∞) (side : K → ℚ)
    (decomp : ∀ k, usable (fail k) →
      amount k ≤ ENNReal.ofReal ((a k).amount (ξ k) : ℝ) + raw k)
    (debit : ∀ k, usable (fail k) → ENNReal.ofReal (side k : ℝ) + raw k ≤ gap k)
    (rated : ∀ k L, Stopped.permitted (Q - 2) L → usable (fail k) →
      (a k).rated (fun e => ((p k e).scene (fail k)).game) L ∧ (a k).fee (ξ k) ≤ side k)
    (other : ∀ k, ¬usable (fail k) → amount k ≤ 1) :
    Comparison P fail (fun k => coins (ξ k) Q) (fun k j => (p k j.1.1).value)
      (fun k => (a k).driver) (fun _ _ => 0) Q amount gap := by
  have su (f : Failures) (h : strong f) : usable f :=
    ⟨h.1, by have := h.2.1; omega, by have := h.2.2.1; omega, by have := h.2.2.2; omega⟩
  have pass (k : K) (hu : usable (fail k)) (x : ℚ) (h : (a k).amount (ξ k) ≤ x + side k) :
      amount k ≤ ENNReal.ofReal (x : ℝ) + gap k := by
    refine (decomp k hu).trans ?_
    have u := ENNReal.ofReal_le_ofReal
      (Rat.cast_le.mpr h : (((a k).amount (ξ k) : ℚ) : ℝ) ≤ ((x + side k : ℚ) : ℝ))
    rw [Rat.cast_add] at u
    refine (add_le_add (u.trans ENNReal.ofReal_add_le) (le_refl (raw k))).trans ?_
    rw [add_assoc]
    exact add_le_add le_rfl (debit k hu)
  refine ⟨?_, ?_, other⟩
  · intro L hl w k h
    have hu := su (fail k) h
    obtain ⟨pr, c⟩ := rated k L hl hu
    have e : (fun e => ((p k e).scene (fail k)).game) =
        fun e => (Strong2754P.postedMasked P (p k e).value (fail k) h).game :=
      funext fun e => Physical.BasisP.main_game (p k e) (fail k) h
    rw [e] at pr
    apply pass k hu
    exact ((a k).covered (ξ k) _ L w pr).trans (add_le_add le_rfl c)
  · intro w k ns hu
    obtain ⟨pr, c⟩ := rated k (2 ^ 40) (Or.inl rfl) hu
    have e : (fun e => ((p k e).scene (fail k)).game) =
        fun e => (Wide.Scan2754P.game P (Wide.data hu) (p k e).value) :=
      funext fun e => Physical.BasisP.rare_game (p k e) (fail k) ns hu
    rw [e] at pr
    apply pass k hu
    simp only [rareCost, pow_zero, sub_self, add_zero]
    exact ((a k).covered (ξ k) _ (2 ^ 40) w pr).trans (add_le_add le_rfl c)

#print axioms comparison_of_auditP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
