import Uniform2752M1

/-!
# The warm input: `lowBill exactValid` → `ClosedHigh.Screened` from the physical retained sum

Paper: docs/reduction/Uniform2754WorkerThreePhysicalFour.md (branch bramcohen/greimela-73-census at
262789e739; unrefereed, a referee reading in parallel), §3. Rates are main's original rates (the
revision `57fda330` of the note is an ancestor of main); no `Current`, no guide, no history price,
no posted table.

Statements.
* `screened_physical`: from the physical retained bound `retain : ∑ i, retainedAt i ≤ F + 123/1000`
  and the five raw bounds of the receipt (`triple`, `other`, `gap`, `late`, and the raw deep bound
  `large : 10^6 * largeBill (during deepRate) ≤ D`), the screen
  `ClosedHigh.Screened S RaisedChecks (receiptTotal F Y C G E) D` for every sheet `S`. Proof as the
  note §3: `splitTotal` for the budget, `lowBill exactValid` with balance by `receiptTotal`'s
  definition (the 9.199 enters here; the 0.123 is in `retain`), `large / 10^6`, and
  `PairedLow.verified`. This is `m1_screened` with `ReceiptCut.table` replaced by `retain`.
* `prices_physical`: the same packaged by `screenedPricesAt` at `S.scale = 5713/4002`, as `m1_prices`
  (Uniform2752M1:81), with the both-charge bound `v` a hypothesis.
* `screened_walk`: the note's numeric instance, Walk row: `F = 1062.628088447` (direct 958.914184783
  plus terminal 103.713903664, note §2 table), with the §2 output as the named input `warm`.

Named inputs (unrefereed numeric claims, per the note): `retain` / `warm` (§2, the direct witnesses
on `1ecf9bd5` plus the terminal stage inequalities), the five receipt bounds `Y C G E D`, and `v`.

Joint satisfiability is claimed for `screened_physical` and `prices_physical` only, the two the
referee checked: their inputs are upper bounds on fixed rationals, so they hold with `F` the actual
retained sum less 0.123 and `Y C G E D v` the actual costs (as `m1_satisfiable`). No such claim is
made for `screened_walk` or for the module as a whole: its named input `warm` fixes `F` to the Walk
figure, so it holds only if the §2 bound does.
`Current` (`Uniform2754ChainRimWarmIdle`) is not in the import closure (5,187 local modules,
checked by walking the imports).
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Note §3: the physical retained bound and the five raw receipt bounds give the screen. -/
theorem screened_physical {F Y C G E D : ℚ}
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (triple : totalCost tripleRows ≤ Y) (other : totalCost otherRows ≤ C)
    (gap : totalCost gapRows ≤ G) (late : Edge.late * 10^6 ≤ E)
    (large : 10^6 * largeBill (during deepRate) ≤ D) (S : Ledger2752.Sheet) :
    Ledger2752.ClosedHigh.Screened S Uniform2754.PairedLow.RaisedChecks
      (receiptTotal F Y C G E) D := by
  have budget : (∑ i, cost exactRows i) ≤ Y + C + G := by
    have h := splitTotal
    unfold totalCost at h triple other gap
    rw [h]
    linarith only [triple, other, gap]
  refine ⟨Uniform2754.PairedLow.verified,
    lowBill exactValid budget late retain (by unfold receiptTotal; linarith only), ?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)]
  linarith only [large]

/-- `m1_prices` from the physical form. -/
theorem prices_physical {F Y C G E D v : ℚ}
    (retain : (∑ i : Fin 26, retainedAt i) ≤ F + 123/1000)
    (triple : totalCost tripleRows ≤ Y) (other : totalCost otherRows ≤ C)
    (gap : totalCost gapRows ≤ G) (late : Edge.late * 10^6 ≤ E)
    (large : 10^6 * largeBill (during deepRate) ≤ D)
    (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (both : Ledger2752.charge S (largeBill (during bothRate)) ≤ v) :
    Ledger2752.Prices S (5713/4379 * (2786815191/10^6))
      (5713/4002 * receiptTotal F Y C G E) (5713/4002 * D) v := by
  have h := Ledger2752.ClosedHigh.screenedPricesAt S (by rw [hS]; norm_num)
    (screened_physical retain triple other gap late large S) (paired_candidate S hS) both
  rw [hS] at h
  exact h

/-- Note §2 table, Walk row: `F = 958.914184783 + 103.713903664`. -/
def walkF : ℚ := 1062628088447/10^9

theorem walkF_eq : walkF = 958914184783/10^9 + 103713903664/10^9 := by
  unfold walkF; norm_num

/-- The numeric instance at the Walk row, with the §2 output as the named input `warm`. -/
theorem screened_walk {Y C G E D : ℚ}
    (warm : (∑ i : Fin 26, retainedAt i) ≤ walkF + 123/1000)
    (triple : totalCost tripleRows ≤ Y) (other : totalCost otherRows ≤ C)
    (gap : totalCost gapRows ≤ G) (late : Edge.late * 10^6 ≤ E)
    (large : 10^6 * largeBill (during deepRate) ≤ D) (S : Ledger2752.Sheet) :
    Ledger2752.ClosedHigh.Screened S Uniform2754.PairedLow.RaisedChecks
      (receiptTotal walkF Y C G E) D :=
  screened_physical warm triple other gap late large S

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
