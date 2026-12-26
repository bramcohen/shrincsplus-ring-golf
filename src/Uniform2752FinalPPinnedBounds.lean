import Uniform2752FinalPPoint2752
import Uniform2754DrawPScale
import Alias29ContactsBill
import Alias29ContactsFirstAll
import Alias29ContactsWaveBill

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart), adapted in style from `Uniform2752FinalPFixedRow` lines 83-85 (the target form of the three ledger
inequalities) and from the Contacts bounds `tableDirect` (Alias29ContactsBill), `tableFirst` (Alias29ContactsFirstAll) and
`reducedHeavy` (Alias29ContactsWaveBill), with the `point2752` / `ratio` style of `Uniform2752FinalPDiagColumn`.

The three conclusions `mean_point2752`, `regular_point2752`, `high_point2752` are exactly the pinned hypotheses `mean`, `regular`,
`high` of `witnessed_scanOffAPinned` (Uniform2752FinalPTopOffsetAPinned) at `P = point2752`
(`Draw2754P.ratio point2752 = 5713/4002`, `K = 5713`). `mean` and `regular` hold for every certified plan `P : Plan`
(`Certified P`), `high` needs no plan (it uses `reducedHeavy` with `coreHeavy`). `ratio_point2752_nonneg` is the sign fact used
by the three.

Constants: `ratio point2752` is the only function of the scan point; the `168/10^6` of `reducedHeavy`, the `2/10^16` of the
pooled cost, the `40000/10^6` mean cap, the tables `repairRate`, `quoteOwners P`, `quoteFirst P`, `coreHeavy` are the literals of
the 2,754 line.

NOT here: the three scaled table totals `hm`, `hr`, `hh`. They are numeric (status (c)): they are to be supplied by the candidate
tables. At 2,754 they are Uniform2754PolicyMargin.directPrice / meanPrice with scale 4379/4002; the 2,754 closure `Ledger2754.joint`
is hard-wired to that scale and does not give them at `ratio point2752 = 5713/4002`.

Named hypotheses and 5713 status: `cert : Certified P` (b) (a plan certificate, the candidate supplies the plan);
`hm` (c) (mean total), `hr` (c) (direct total, with `R`, `a`), `hh` (c) (heavy total, with `dd`).
Joint satisfiability: `hm`, `hr`, `hh` are the open numeric inputs and nothing here claims they hold; they are satisfiable for
suitable `a`, `dd` (large enough), and `cert` for the plan taken from the certified candidate tables. There is no vacuous witness
claimed. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths RateAudit Batch
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open scoped Classical
noncomputable section

theorem ratio_point2752_nonneg : 0 ≤ Draw2754P.ratio point2752 :=
  (Draw2754P.ratio_pos point2752).le

theorem mean_point2752 {P : Plan} (cert : Certified P)
    (hm : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteFirst P)) ≤ 40000/10^6) :
    Draw2754P.ratio point2752 * actualGrid.sumFee Load.linearFee ≤ 40000/10^6 :=
  (mul_le_mul_of_nonneg_left (tableFirst cert) ratio_point2752_nonneg).trans hm

theorem regular_point2752 {P : Plan} (cert : Certified P) {R a : ℚ}
    (hr : Draw2754P.ratio point2752 * (tableCost repairRate + tableCost (quoteOwners P)) + R ≤ a/10^6) :
    Draw2754P.ratio point2752 * actualGrid.sumFee Load.directFee + R ≤ a/10^6 := by
  have h := mul_le_mul_of_nonneg_left (tableDirect cert) ratio_point2752_nonneg
  linarith

theorem high_point2752 {dd : ℚ}
    (hh : Draw2754P.ratio point2752 * (largeBill coreHeavy + 168/10^6 + 2/10^16) ≤ dd/10^6) :
    Draw2754P.ratio point2752 * (actualHeavy.pooledCost + 2/10^16) ≤ dd/10^6 := by
  have h := mul_le_mul_of_nonneg_left
    (show actualHeavy.pooledCost + 2/10^16 ≤ largeBill coreHeavy + 168/10^6 + 2/10^16 by
      linarith [reducedHeavy]) ratio_point2752_nonneg
  exact h.trans hh

#print axioms ratio_point2752_nonneg
#print axioms mean_point2752
#print axioms regular_point2752
#print axioms high_point2752
end
end Short2755.Primary.RootGame.Alias29.Reentry
