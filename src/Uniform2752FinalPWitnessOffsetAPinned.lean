import Uniform2752FinalPWitnessPinned
import Uniform2752FinalPWindowBoundOffsetA
/-!
Statement and proofs; built by the lead before landing.

Adapted from `Uniform2752FinalPWitnessOffsetA.lean` (on main; `witnessedOffA`); changes: the window grid index type is `Whole`, the witness is
`WitnessPinned` (windows with `u.g = actualGrid` and `u.c = actualHeavy`, from `Uniform2752FinalPWitnessPinned`), and `mean`, `regular`, `high`,
`quoteDiag`, `cellDiag`, `diagL` are stated once over the actual data instead of for every window. Namespace `Strong2754P`.

* `quoteDiag : Fin 3 → Fin 28 → ℚ` is one fixed table;
* `cellDiag : 380688 ≤ Q-2 → ∀ k i, (actualGrid.dist k i).ev (fun b => ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i` (the original has the `380688 ≤ Q-2` premise and `u.g`);
* `diagL : ∀ w : Row, 380688 ≤ Q-2 → ratio P * tableCost quoteDiag ≤ (Fo w * L)/10^6` (the original has `Fo u.row` for every window; `Fo`, `D` stay generic row functions);
* `hdPos`, `hdb`, `hF` stay per window (over `Window P Whole I J (Q-2) p`) as in the original.
The proof is that of `witnessedOffA`; the window call passes `quoteDiag` directly, and `mean`, `regular`, `high`, `cellDiag` are transported to `w.g`, `w.c` by
rewriting with `hw.1 : w.g = actualGrid`, `hw.2 : w.c = actualHeavy`.

The pin is the point: with free window fields, `high` for every window is unsatisfiable (a window with `c.f` raised on `29 ≤ j ≤ 98` keeps `Charges` and
`HighLaw` valid and makes `pooledCost` unbounded), so `mean`, `regular`, `high` are stated once over `actualGrid` / `actualHeavy`. `Pinned` fixes only `g` and `c`,
the only fields those hypotheses (and `cellDiag`) mention. `Pinned` is an obligation on the producer of the `WitnessPinned`, not proved here. `hF` stays over every
window and is a separate open check.

Constants that became functions of `P`, and literals that stay: as in `witnessedOffA` and `Window.boundOffA`.

Named hypotheses and 5713 status:
(a) none new;
(b) `hE : MeanCapEnds H` (`meanCapEnds_5713`), `hS : EndSmaller H` (`end_smaller_5713`), `hK : InScanH H P` (acceptance interval, CandidateObligations
    items 1 and 15, `InScan5713`), `D`, `Fo`, `L`, `hdPos`, `quoteDiag` (data supplied by the consumer);
(c) open numeric items: `hv`, `hdb`, `hF`, `cellDiag`, `diagL` (84-cell check, 2,137 against `F*L` = 5,480 for `F` 28/100, `L` 19573), `Lg` (ledger),
    `F : ShortWeak P d B`, `total`, `hd`, `mean`, `regular`, `high`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: `D w = cutoff P`, `quoteDiag k i` := the cell mean of `ordDiag` on `actualGrid` (`cellDiag` is `le_rfl`), `Fo w*L := 10^6*ratio P*tableCost quoteDiag`
(`diagL` is `le_rfl`); `hv` as for `witnessedOffAdd3`; the rest are the hypotheses of `witnessedPinned`. The witness is not vacuous provided the producer pins
(the fixed-row window of `Uniform2752FinalPFixedRow` is at `actualGrid`, `actualHeavy`).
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

theorem witnessedOffAPinned (P : _root_.Alias29.U2754.DigestP.Point) {H : ℕ} (hE : MeanCapEnds H) (hS : EndSmaller H)
    (hK : InScanH H P) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    {d B : ℚ} (F : Final2754P.ShortWeak P d B)
    (D Fo : Row → ℚ) (L cap heavy lin R : ℚ) (hv : Draw2754P.FundedOff.ValidAtOff P D Fo L cap heavy lin) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ cap) (hd : dd ≤ heavy)
    {I J : Type} [Fintype I] [Fintype J]
    (hdPos : ∀ {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 → 0 < D u.row)
    (hdb : ∀ {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 → D u.row ≤ Draw2754P.cutoff P)
    (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (cellDiag : 380688 ≤ Q-2 →
      ∀ k i, (actualGrid.dist k i).ev (fun b => Draw2754P.ordDiag (actualGrid.cell k i b)) ≤ quoteDiag k i)
    (diagL : ∀ w : Row, 380688 ≤ Q-2 →
      Draw2754P.ratio P * Reentry.tableCost quoteDiag ≤ (Fo w*L)/10^6)
    (mean : Draw2754P.ratio P*actualGrid.sumFee Load.linearFee ≤ lin/10^6)
    (regular : Draw2754P.ratio P*actualGrid.sumFee Load.directFee + R ≤ a/10^6)
    (high : Draw2754P.ratio P*(actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window P Whole I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw P (u.m k) (u.carry k)) (Draw2754P.readHeader P (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : WitnessPinned keys fail pay Q actual P d I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply Final2754.mixed_horizon keys fail pay Q low e.law _ _ e.unit actual e.bridge
  · intro k hk
    by_cases large : 380688 ≤ Q-2
    · obtain ⟨p,hp,w,hw⟩ := e.window k hk large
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

#print axioms witnessedOffAPinned
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
