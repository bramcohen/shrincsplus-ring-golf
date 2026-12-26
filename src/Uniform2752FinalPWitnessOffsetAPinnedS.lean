import Uniform2752FinalPWitnessFromRow
import Uniform2752FinalPWitnessOffsetAPinned

/-!
Statement and proofs; built by the lead before landing.

Statement first. `witnessedOffAPinnedS`: `witnessedOffAPinned` (Uniform2752FinalPWitnessOffsetAPinned) over the sigma-form witness
`WitnessPinnedS` (Uniform2752FinalPWitnessFromRow): the same conclusion `actual <= ofReal (Q * (1/2^127))`, the same hypotheses, with
`{I J : Type} [Fintype I] [Fintype J]` removed as parameters and `hdPos`, `hdb`, `hF` quantified over all `I J` (they only mention the window), and
`e : WitnessPinnedS keys fail pay Q actual P d`.

Adapted from Uniform2752FinalPWitnessOffsetAPinned (`witnessedOffAPinned`); changes: (1) `I J` are per-key existentials of `e.window`, so the proof starts with
`obtain ⟨I,J,iI,iJ,p,hp,w,hw⟩ := e.window k hk large`; (2) `hdPos hdb hF` are quantified over `I J`; the rest of the proof is unchanged.
Named hypotheses and 5713 status as in `witnessedOffAPinned`; the pin `Pinned w` is carried by `e`. Joint satisfiability: as for `witnessedOffAPinned`
(the window of `rowWindow` of Uniform2752FinalPWitnessFromRow is pinned by `rfl`).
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

theorem witnessedOffAPinnedS (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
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
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {I J : Type} [Fintype I] [Fintype J] {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinnedS keys fail pay Q actual P d) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨I,J,iI,iJ,p,hp,w,hw⟩ := e.window k hk large
      exact hp.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr
        (Draw2754P.Window.boundOffA P D Fo L cap heavy lin R hv R0 w large total hd (hdPos w large) (hdb w large)
          quoteDiag (by rw [hw.1]; exact cellDiag large) (diagL w.row large)
          (by rw [hw.1]; exact mean) (by rw [hw.1]; exact regular) (by rw [hw.2]; exact high) (hF w large))))
    · obtain ⟨u,hu⟩ := e.short k hk (by omega)
      have m := Final2754P.short_price P F oneKey (fun _ => u) (Q-2) (by omega) (by omega)
        (short_mean hE P hK Lg oneKey (fun _ => u))
      unfold Sm.avg at m
      rw [RootGame.const] at m
      exact hu.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr m))
  · intro k hk h
    obtain ⟨w,t,n,hw,size,hn,paid⟩ := e.weak k hk h
    have b : WeakCase P (Q-2) (pay k) :=
      ⟨Wide.data h, clean hE P hK Lg, w, hw, size, _, Wide.Scan2754P.once P h t hK, n, hn, paid⟩
    exact WeakCase.bound P hS hK F b (by omega)

#print axioms witnessedOffAPinnedS
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
