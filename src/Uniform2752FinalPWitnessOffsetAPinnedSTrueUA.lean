import Uniform2752FinalPWindowBoundOffsetATrue
import Uniform2752FinalPWitnessPinned
import Uniform2752FinalPWitnessUA

/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWitnessOffsetAPinnedSTrueLP` (on main): `witnessedOffAPinnedSTLP`; changes: the witness `e` is `WitnessPinnedUA keys fail pay Q actual P`
(`Uniform2752FinalPWitnessUA`: `short` and `weak` in allowance form), so the `short` and `weak` branches of `Final2754.mixed_horizon` are `e.short k hk (by omega)` and
`e.weak k hk h` and the ledger `Lg`, the interval data `hE`, `hS`, `hK` and `F : ShortWeak` are no longer arguments (they were used only for the short and weak branches); the window
branch (`Window.boundOffAT`) and the remaining hypotheses are unchanged. The theorem is `witnessedOffAPinnedSTUA`. Joint satisfiability: as `witnessedOffAPinnedSTLP`.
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
theorem witnessedOffAPinnedSTUA (P : _root_.Alias29.U2754.DigestP.Point)
    (D Fo : Row → ℚ) (L cap heavy lin R : ℚ) (hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    (hdPos : ∀ {I J : Type} [Fintype I] [Fintype J] {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 → 0 < D u.row)
    (hdb : ∀ {I J : Type} [Fintype I] [Fintype J] {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 → D u.row ≤ Draw2754P.cutoff P)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (diagL : ∀ w : Row, 380688 ≤ Q-2 →
      Draw2754P.ratio P * Reentry.tableCost quoteDiag ≤ (Fo w*L)/10^6)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Draw2754P.trueDirectFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {I J : Type} [Fintype I] [Fintype J] {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinnedUA keys fail pay Q actual P) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨I,J,iI,iJ,p,hp,w,hw⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.boundOffAT P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large)
          quoteDiag (by rw [hw.1]; exact cellDiag large) (diagL w.row large)
          (by rw [hw.1]; exact mean) (by rw [hw.1]; exact regular) (by rw [hw.2]; exact high) (hF w large))))
    · exact e.short k hk (by omega)
  · intro k hk h
    exact e.weak k hk h

#print axioms witnessedOffAPinnedSTUA
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
