import Uniform2752FinalPFundedOffPoint
import Alias29ContactsBill

/-! Statement and proofs; built by the lead before landing.

New file (no old counterpart: it only turns the published column total into the scalar check `diagL` of the A-chain at the scan point).

`diagL_point2752`: the check of `fromDrawsOffsetA` and its twins (`diagL : ratio P * tableCost quoteDiag <= (F*L)/10^6`) at
`P = point2752`, `F = Fpt w = 28/100`, `L = 19573`, from ONE hypothesis on the column,
`hcol : ratio point2752 * tableCost quoteDiag <= 4337974957912/10^15`.

Units, so that the hypothesis can be checked against the published column (CandidateOrdinaryTables.md, clipped-square column):
the table gives the ordinary total `4337.974957912` in scaled mu-G, as the sum of `W*Q` with `W` the common price `Load.commonPrice` of
`tableCost` and the weights carrying `s = K/4002` once (CandidateOrdinaryMap D4); so `ratio point2752 * tableCost quoteDiag` is that
total divided by `10^6`, i.e. `4337.974957912/10^6 = 4337974957912/10^15`, the same units as `(F*L)/10^6 = 5480.44/10^6`. If the
published total does not already contain the factor `ratio point2752` (so it is `tableCost quoteDiag * 10^6`), then the hypothesis has to
be read as `tableCost quoteDiag <= 4337974957912/10^15` and the check would read `1.4275 * 4337.97 = 6192 > 5480` and FAIL; this module
assumes the first reading, the one under which the column is `<= 5480`.

Named hypotheses and 5713 status: `hcol` (c) (the column total; its proof is the table, then `cellDiag` per cell is the separate item).
Joint satisfiability: `quoteDiag := 0` makes `hcol` true (`tableCost 0 = 0`), and `4337974957912/10^15 <= 5480.44/10^6` is the
arithmetic of the conclusion. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
noncomputable section

theorem diagL_point2752 (quoteDiag : Fin 3 → Fin 28 → ℚ)
    (hcol : ratio point2752 * Reentry.tableCost quoteDiag ≤ 4337974957912/10^15) (w : Row) :
    ratio point2752 * Reentry.tableCost quoteDiag ≤ (Fpt w * 19573)/10^6 := by
  rw [Fpt_eq]
  exact hcol.trans (by norm_num)

#print axioms diagL_point2752
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPoint
