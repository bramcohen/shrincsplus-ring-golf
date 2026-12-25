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

/-! The cut form of the high bound (CandidateReceiptMap, E1).

`Receipt.large` bounds `largeBill deepRate`, the loads above 28 without the edge cut.  The
obligations page and the consumers (`pricedBalance`, `Settled`, `JoinedPrices`, `Budget`) use
`largeBill (during deepRate)`, where `during` sets the rate to zero from load `edgeCut k` upward.
Costs are nonnegative (`receiptOccurrenceNN`), so the cut rate is pointwise at most the uncut one,
`largeMonotone` gives `largeBill (during deepRate) <= largeBill deepRate`, and the uncut field
implies the cut one (`Receipt.largeCut`).  The converse does not hold: a `D` proved only for the
cut form does not supply `Receipt.large`.  `ReceiptCut` is the receipt whose last field is the cut
form; `Receipt.toCut` maps into it and `ReceiptCut.small` is the same conclusion as
`Receipt.small`, with no use of the uncut field. -/

theorem receiptOccurrenceNN (A : Occurrence) (k : Fin 3) (n : ℕ) :
    0 ≤ occurrenceCost A k n := by
  unfold occurrenceCost avg
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro a _
  apply mul_nonneg (Load.capPos _) (div_nonneg _ (Nat.cast_nonneg _))
  apply sum_nonneg
  intro r _
  exact ite_nonneg zero_le_one le_rfl

theorem receiptDeepRateNN (k : Fin 3) (n : ℕ) : 0 ≤ deepRate k n := by
  unfold deepRate
  exact sum_nonneg fun j _ => receiptOccurrenceNN (deepAt j.val) k n

theorem receiptDuringLe (k : Fin 3) (n : ℕ) : during deepRate k n ≤ deepRate k n := by
  show (if n < edgeCut k then deepRate k n else 0) ≤ deepRate k n
  split
  · exact le_rfl
  · exact receiptDeepRateNN k n

theorem largeBill_during_le : largeBill (during deepRate) ≤ largeBill deepRate :=
  largeMonotone (fun k n _ _ => receiptDuringLe k n)

theorem Receipt.largeCut {guide : Guide} {F Y C G E D : ℚ} (r : Receipt guide F Y C G E D) :
    10^6 * largeBill (during deepRate) ≤ D := by
  have h := largeBill_during_le
  have u := r.large
  linarith only [h, u]

structure ReceiptCut (guide : Guide) (F Y C G E D : ℚ) : Prop where
  table : 10^6 * tableCost (posted (netComputed guide) 26) ≤ F
  triple : totalCost tripleRows ≤ Y
  other : totalCost otherRows ≤ C
  gap : totalCost gapRows ≤ G
  late : Edge.late * 10^6 ≤ E
  large : 10^6 * largeBill (during deepRate) ≤ D

theorem Receipt.toCut {guide : Guide} {F Y C G E D : ℚ} (r : Receipt guide F Y C G E D) :
    ReceiptCut guide F Y C G E D :=
  ⟨r.table, r.triple, r.other, r.gap, r.late, r.largeCut⟩

theorem ReceiptCut.small {guide : Guide} {F Y C G E D : ℚ} (c : ReceiptCut guide F Y C G E D) :
    10^6 * smallBill deepRate ≤ F + 123/1000 + Y + C + G + E + 9199/1000 :=
  Receipt.small (D := 10^6 * largeBill deepRate)
    ⟨c.table, c.triple, c.other, c.gap, c.late, le_rfl⟩

#print axioms receiptOccurrenceNN
#print axioms receiptDeepRateNN
#print axioms receiptDuringLe
#print axioms largeBill_during_le
#print axioms Receipt.largeCut
#print axioms Receipt.toCut
#print axioms ReceiptCut.small
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
