import Uniform2752FinalPForecast
import Uniform2752FinalPWindow
import Uniform2752FinalPPoint2752

/-!
Statement and proofs; built by the lead before landing.

New small module (no old counterpart), namespace `Draw2754P` (where `Window` and `forecast_5713` live). It shows that the per-window
header forecast `hF` of `Window.bound` (Uniform2752FinalPWindow) holds for EVERY window at `point2752` (K = 5713), with no pin on the
window's free fields (`g`, `c`, `x`, `y`, `e`, `m`, `carry`, `ν`, `trial`).

* `row_tight`: from `(w,r) ∈ AllRows.rows` get `w ∈ tightTable` (the same defeq `AllRows.coverage` uses in the other direction).
* `hF_point2752`: for every `u : Window point2752 G I J q p` and every `y'` with the `readHeader` read bound, `u.trial.tape.ev (sumAt y') ≤ 30980811/151000000000000`.

Why no pin is needed: `header_forecast` (Uniform2752FinalPForecast, via `forecast_5713`) bounds `μ.ev (sumAt y)` by a supremum over `ν`, `m`, `carry`,
`μ` and `y`; the only property of the row it uses is `w ∈ tightTable`, and that comes from the field `u.entry : (u.row,u.rate) ∈ AllRows.rows`.
`Tape.ev` is `Law.ev` of the parent `toLaw` (`Tape` extends `Law`), so `u.trial.tape.ev` is `u.trial.tape.toLaw.ev` by definition.

Constants: `R = 30980811/151000000000000 = (5713/4379)*(157263/10^12)` (the 2,754 bound `157263/10^12` times `5713/4379`, as in `forecast_5713`).
Literals that stay: `2^40`, `512`, `157263/10^12`, the reference point `4379`, the tree/price data of the 2,754 line.

Named hypotheses and 5713 status:
(a) none beyond the window itself;
(b) `InScanH 5713 point2752` (acceptance interval, CandidateObligations items 1 and 15): `point2752_inScan`, used inside `forecast_5713`;
(c) none: `w ∈ tightTable` is discharged from `u.entry` by `row_tight`, and the read bound is the hypothesis of `hF` itself.

Joint satisfiability: `point2752_inScan` is a theorem and `w ∈ tightTable` follows from `entry`; a window exists whenever the producer supplies one
(the statement is a universal one over windows, vacuous only if no window exists, which is not claimed here).
-/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch Reentry
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_inScan)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open CellChoice.Build
open scoped ENNReal

theorem row_tight {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows) : w ∈ tightTable := by
  have hm : w ∈ AllRows.rows.map Prod.fst := List.mem_map.mpr ⟨(w,r),h,rfl⟩
  exact hm
#print axioms row_tight

theorem hF_point2752 {G I J : Type} [Fintype G] [Fintype I] [Fintype J] {q : ℕ} {p : ℚ}
    (u : Window point2752 G I J q p) :
    ∀ y' : Place → I → ℚ, (∀ j, u.trial.tape.ev (y' j) ≤ u.ν.ev fun k =>
      batch (conditionalDraw point2752 (u.m k) (u.carry k)) (readHeader point2752 (u.m k) j)
        (2^40+u.row.cap) (fun _ => 0) default) →
      u.trial.tape.ev (sumAt y') ≤ 30980811/151000000000000 :=
  fun y' h => forecast_5713 point2752 point2752_inScan u.row (row_tight u.entry) u.ν u.m u.carry
    u.trial.tape.toLaw y' h
#print axioms hF_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
