import Uniform2752FinalPTop
import Uniform2752FinalPWitnessOffsetA
import Uniform2752FinalPTopOffsetAdd
import Uniform2752FinalPFundedOffPoint
/-!
Statement and proofs; built by the lead before landing.

Fix (A), module 5. ADAPTED from `witnessed_scanOffAdd3` (Uniform2752FinalPTopOffsetAdd3.lean, on main), with the final call `witnessedOffAdd3` replaced by
`witnessedOffA` (Uniform2752FinalPWitnessOffsetA.lean). Namespace `Strong2754P`. `dptEntry` is imported from `Uniform2752FinalPTopOffsetAdd`, not restated.

Statement: `witnessed_scanOffA` at `P = point2752` (K = 5713, `P.h = 197`) with the funding data of `validAtOff_point2752`:
`D := Dpt`, `Fo := Fpt` (`= 28/100`), `L := 19573`, `cap := 21423`, `heavy := 1850`, `lin := 40000`, `hv := validAtOff_point2752`;
`hdPos`, `hdb` from `dptEntry` and `cutoff_point2752`; `F : ShortWeak P d B` is `shortWeak_interval E P hK`.

Changes against `witnessed_scanOffAdd3`: the hypothesis `hzero` is removed; `quoteDiag cellDiag diagL` stay quantified per window `u` (every window with
`380688 <= Q-2`, `quoteDiag` a function of the window), `diagL` at `Fpt u.row*19573`. Everything else, including the conclusion
`actual <= ENNReal.ofReal (Q*(1/2^127))`, is unchanged.

Literals that stay: `6`, `28688/10000`, `380688`, `2^127`, and the funding data `19573`, `21423`, `1850`, `40000`, `28/100`.

Named hypotheses and 5713 status:
(a) none new;
(b) `hK : InScanH H point2752` (acceptance interval, CandidateObligations items 1 and 15; `InScan5713`), `E : Ends H` (`ends_5713`),
    `hS : EndSmaller H` (`end_smaller_5713`), `hE : MeanCapEnds H` (`meanCapEnds_5713`), `quoteDiag` (consumer data);
(c) open: `Lg : External.Ledger actualLaw largeLaw aL dL`, `R0`, `total`, `hd`, `mean`, `regular`, `high`, `hF`, `cellDiag`, `diagL`
    (84-cell check, 2,137 against `F*L` = 5,480 for `F` 28/100, `L` 19573). The funding check `hv` is `validAtOff_point2752`.
No `_5713` corollary is stated: the (c) items are not discharged by existing `_5713` lemmas.

Joint satisfiability: works on the ACTUAL grid, with no ordinary-only-grid obligation and no repair term (Fix (A): clip at `w0 = dOff/ratio P`): `hv` is a closed literal;
`quoteDiag u` := the cell mean of `ordDiag` on `u.g` (`cellDiag` is `le_rfl`) and `diagL` holds when the table cost is at most `Fpt u.row*19573/10^6`
(2,137 against 5,480 at the candidate); the rest as in `witnessed_scanOffAdd3` with `InScanH 5713 point2752` proved.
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
open Draw2754P.FundedOffPoint

variable {K : Type} (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)

theorem witnessed_scanOffA {H : ℕ} (E : Ends H) (hE : MeanCapEnds H)
    (hS : EndSmaller H) (hK : InScanH H point2752) {aL dL : ℚ} (Lg : External.Ledger actualLaw largeLaw aL dL)
    (R : ℚ) (R0 : 0 ≤ R)
    {a dd : ℚ} (total : a+dd ≤ 21423) (hd : dd ≤ 1850)
    {G I J : Type} [Fintype G] [Fintype I] [Fintype J]
    (quoteDiag : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), Fin 3 → Fin 28 → ℚ)
    (cellDiag : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ k i, (u.g.dist k i).ev (fun b => Draw2754P.ordDiag (u.g.cell k i b)) ≤ quoteDiag u k i)
    (diagL : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752 * Reentry.tableCost (quoteDiag u) ≤ (Fpt u.row*19573)/10^6)
    (mean : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.linearFee ≤ 40000/10^6)
    (regular : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*u.g.sumFee Load.directFee + R ≤ a/10^6)
    (high : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      Draw2754P.ratio point2752*(u.c.pooledCost + 2/10^16) ≤ dd/10^6)
    (hF : ∀ {p : ℚ} (u : Draw2754P.Window point2752 G I J (Q-2) p), 380688 ≤ Q-2 →
      ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
        batch (Draw2754P.conditionalDraw point2752 (u.m k) (u.carry k)) (Draw2754P.readHeader point2752 (u.m k) j)
          (2^40+u.row.cap) (fun _ => 0) default) → u.trial.tape.ev (sumAt y') ≤ R)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual point2752 6 G I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
  witnessedOffA keys fail pay Q actual point2752 hE hS hK Lg (shortWeak_interval E point2752 hK) Dpt Fpt
    19573 21423 1850 40000 R validAtOff_point2752 R0 total hd
    (fun u _ => (dptEntry u.entry).1)
    (fun u _ => by
      rw [Draw2754P.FundedOffPointA.cutoff_point2752]
      exact (dptEntry u.entry).2)
    quoteDiag cellDiag diagL mean regular high hF low e

#print axioms witnessed_scanOffA
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
