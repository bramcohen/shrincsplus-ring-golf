import Uniform2752FinalPFundedOffPoint
import Alias29ContactsBill

/-! Statement and proofs; built by the lead before landing.

New file (no old counterpart: it only turns a column total into the scalar check `diagL` of the A-chain at the scan point).

`diagL_point2752`: the check of `fromDrawsOffsetA` and its twins (`diagL : ratio P * tableCost quoteDiag <= (F*L)/10^6`) at
`P = point2752`, `F = Fpt w = 28/100`, `L = 19573`, from the column total as a PARAMETER `c`: `hcol : ratio point2752 * tableCost
quoteDiag <= c` and `hc : c <= (28/100 * 19573)/10^6`. So the figure is not fixed here: whatever total the table check confirms
is plugged in as `c` (the published one-sided total 4337.974957912 is under repair; `4337974957912/10^15` was the earlier value).
Units: `c` is in the units of `(F*L)/10^6 = 5480.44/10^6`, i.e. the scaled mu-G total over 10^6 AFTER the factor `ratio point2752`
(the weights carry `s = K/4002` once); the units reading is under check by the math worker.

Named hypotheses and 5713 status: `hcol` (c) (the column total), `hc` (a) (finite arithmetic once `c` is fixed).
Joint satisfiability: `quoteDiag := 0`, `c := 0` satisfies both (`tableCost 0 = 0`). -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section

theorem diagL_point2752 (quoteDiag : Fin 3 → Fin 28 → ℚ) (c : ℚ)
    (hcol : ratio point2752 * Reentry.tableCost quoteDiag ≤ c) (hc : c ≤ (28/100 * 19573)/10^6) (w : Row) :
    ratio point2752 * Reentry.tableCost quoteDiag ≤ (Fpt w * 19573)/10^6 := by
  rw [Fpt_eq]
  exact hcol.trans hc

#print axioms diagL_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
