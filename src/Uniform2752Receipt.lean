import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754OrdinaryHistoryProbePickGuide
import Uniform2754FinalLoads21

/-! The common receipt as one conditional theorem (CandidateObligations, "Common receipt", item 2).

With `U = 10^6` and one physical law fixed, a `Receipt guide F Y C G E D` holds the six bounds
simultaneously, exactly as the obligations page lists them:

| field | bound | covers |
|---|---|---|
| `table` | `U * tableCost (posted (netComputed guide) 26) <= F` | layers 28..31, loads 3..28 |
| `triple` | `totalCost tripleRows <= Y` | j = 1..27, loads 4..28, complete cover of length 3 |
| `other` | `totalCost otherRows <= C` | minor (length 4..9) and long (length >= 10) |
| `gap` | `totalCost gapRows <= G` | deep and not complete at horizon 11 |
| `late` | `Edge.late * U <= E` | j = 32..43 |
| `large` | `U * largeBill deepRate <= D` | loads above 28, all layers |

`Receipt.small` concludes `U * smallBill deepRate <= F + 0.123 + Y + C + G + E + 9.199`.
It is assembled from what is on main, with no new proof of a price:
* `numerical26 guide` (PickGuide, from `netComputedLedger` / `net26`): the four deep layers at
  loads 3..28, `tableCost actualFour <= (F + 0.123)/U`;
* `retained_exact` (FinalLoads21): `tableCost actualFour = (sum retainedAt)/U`;
* `splitTotal` (ChainPhysicalInvoiceSplit): `totalCost exactRows = Y + C + G` rows, and `exactValid`;
* `lowBill` (ChainPhysicalInvoiceBudget), which carries `actual_split` (FinalOccurrence21) and
  `outsideSigned` (FinalBalance21) and the layer-zero charge `9.199`.
Not used: `LightTriplePrice.tripleRows_actual`, `LightResidualBridge.residual_le` and
`LightCompletePrice` / `LightIncompletePrice`, the files marked UNTESTED on main.  They are the
way to PRODUCE `Y`, `C`, `G` from the actual ledgers; here those three bounds are fields, so this
theorem does not depend on them.  `large` is carried for the second raw deep bound and is not used
by `small`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Receipt (guide : Guide) (F Y C G E D : ℚ) : Prop where
  table : 10^6 * tableCost (posted (netComputed guide) 26) ≤ F
  triple : totalCost tripleRows ≤ Y
  other : totalCost otherRows ≤ C
  gap : totalCost gapRows ≤ G
  late : Edge.late * 10^6 ≤ E
  large : 10^6 * largeBill deepRate ≤ D

theorem Receipt.small {guide : Guide} {F Y C G E D : ℚ} (r : Receipt guide F Y C G E D) :
    10^6 * smallBill deepRate ≤ F + 123/1000 + Y + C + G + E + 9199/1000 := by
  have four := numerical26 guide (x := F) (by
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)]
    linarith only [r.table])
  have ret : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000 := by
    rw [retained_exact, div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 10^6)] at four
    exact four
  have budget : (∑ i, cost exactRows i) ≤ Y + C + G := by
    change totalCost exactRows ≤ Y + C + G
    rw [splitTotal]
    linarith only [r.triple, r.other, r.gap]
  have low := lowBill exactValid (C := Y + C + G) (L := E) (R := F + 123/1000)
    (lo := F + 123/1000 + Y + C + G + E + 9199/1000) budget r.late ret (le_of_eq (by ring))
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)] at low
  linarith only [low]

theorem Receipt.deep {guide : Guide} {F Y C G E D : ℚ} (r : Receipt guide F Y C G E D) :
    10^6 * smallBill deepRate ≤ F + 123/1000 + Y + C + G + E + 9199/1000 ∧
      10^6 * largeBill deepRate ≤ D := ⟨r.small, r.large⟩

#print axioms Receipt.small
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
