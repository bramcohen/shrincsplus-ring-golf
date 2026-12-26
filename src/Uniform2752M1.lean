import Uniform2752Receipt
import Uniform2752ScreenedCore
import Uniform2752WindowBudget
import Uniform2754PairedLowComplete

/-! M1 at the candidate scale (CandidateObligations item 9, and the conditional part of item 10).

The candidate ledger has scale `s = 5713/4002` (`= 197/138`); the 2,754 ledger `Ledger2754.charge`
has scale `4379/4002` (`Uniform2754.scale`, Uniform2754Margin).  So for any `x`,
`Ledger2752.charge S x = f * Ledger2754.charge x` with `f = 5713/4379 = 197/151`
(`charge_rescale`).  From what is on main:

* `primaryLowClosed` (Uniform2754PairedLowComplete): `Ledger2754.charge (smallBill pairedRate) <= 2786815191/10^6`,
  so `charge S (smallBill pairedRate) <= f * 2786815191/10^6` (`paired_candidate`),
  and that is at most `3636` (`paired_candidate_round`; the exact value is `549002592627/151000000`, about 3635.7788);
* `ReceiptCut.small` (Uniform2752Receipt): `10^6 * smallBill deepRate <= l` with
  `l = F + 123/1000 + Y + C + G + E + 9199/1000`, so `charge S (smallBill deepRate) <= s * l`;
* `ReceiptCut.large`: `10^6 * largeBill (during deepRate) <= D`, so
  `charge S (largeBill (during deepRate)) <= s * D` (the conditional Deep of item 10, in the cut form
  that `pricedBalance`, `Settled`, `JoinedPrices` and `Budget` consume).

Packagings: `m1_screened` gives `ClosedHigh.Screened S RaisedChecks l D` (the `low` conjunct is
`PairedLow.verified`), and `m1_prices` gives `Ledger2752.Prices S (f * 2786815191/10^6) (s * l) (s * D) v`,
with the both-price `v` a hypothesis, so `screenedPricesAt`, `replayFitsMean2752` and `screenedFitsWide`
apply with no further arithmetic.

`M1 l = f * 2786815191/10^6 + s * l` is the common low-and-deep shift of the tables page
(CandidateOrdinaryTables, CandidateProductEquations 4.2): the Excess and Mean totals are
`L = SE + M1 l` and `M = SM + M1 l`, with `SE`, `SM` the exact unrounded ordinary totals, which are
arguments here (they are not in Lean).  `m1_window` is the arithmetic step from the page's three tests
on these totals to the hypotheses of `pageToWindow` (Uniform2752WindowBudget), and through it to
`windowBudget`'s `a + d <= cap`, `d <= 3200` and mean cap.

Not here: `posted_deep` and `Repair.linear`, which the obligations page names for item 9, exist nowhere
on main (CandidateReceiptMap, "Not located") and are not invented; this module uses `Receipt` /
`ReceiptCut` in their place.  The rounding to `10^-9` of the ordinary subtotals is on the tables page and is
not stated here; `SE`, `SM` are any rationals satisfying the hypotheses.  Nothing here proves a price:
the six receipt bounds and `v` remain inputs.

Hypotheses and joint satisfiability: the inputs are a `ReceiptCut guide F Y C G E D`, a sheet `S` with
`S.scale = 5713/4002`, and (for `m1_prices`) a bound `v` on the both charge.  They hold together with
`F, Y, C, G, E, D` set to the true costs and `v` to the true charge, for every `guide`
(`receiptCut_exact`, `m1_satisfiable`), so no statement below is vacuous.

Imports that reach the excluded tree (import closures counted against main 5c25ed431e; the excluded
modules are listed in `tables/EXCLUDED.csv`): the whole closure is 5,163 modules, 320 of them not in
git `src/`.  All 320 are reached through `Uniform2752Receipt` (closure 5,159, already on main);
`Uniform2754PairedLowComplete` (closure 2,786) reaches 236 of them; `Uniform2752ScreenedCore`
(1,225) and `Uniform2752WindowBudget` (1,474) reach none.  So this module adds no excluded module that
`Uniform2752Receipt` does not already import. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch PhysicalRanks Paths RateAudit
open Seam.PhysicalSum
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- The receipt's small deep total `l` of the obligations page. -/
def receiptTotal (F Y C G E : ℚ) : ℚ := F + 123/1000 + Y + C + G + E + 9199/1000

/-- The common low-and-deep shift `M1 = f * 2786.815191 + s * l` at `K = 5713`. -/
def M1 (l : ℚ) : ℚ := 5713/4379 * (2786815191/10^6) + 5713/4002 * l

theorem charge_rescale (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) (x : ℚ) :
    Ledger2752.charge S x = 5713/4379 * Ledger2754.charge x := by
  unfold Ledger2752.charge Ledger2754.charge Uniform2754.scale
  rw [hS]
  ring

theorem paired_candidate (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
    Ledger2752.charge S (smallBill pairedRate) ≤ 5713/4379 * (2786815191/10^6) := by
  rw [charge_rescale S hS]
  have h := Uniform2754.PairedLow.primaryLowClosed
  linarith only [h]

theorem paired_candidate_round (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
    Ledger2752.charge S (smallBill pairedRate) ≤ 3636 := by
  have h := paired_candidate S hS
  linarith only [h]

theorem m1_screened {guide : Guide} {F Y C G E D : ℚ} (r : ReceiptCut guide F Y C G E D)
    (S : Ledger2752.Sheet) :
    Ledger2752.ClosedHigh.Screened S Uniform2754.PairedLow.RaisedChecks
      (receiptTotal F Y C G E) D := by
  refine ⟨Uniform2754.PairedLow.verified, ?_, ?_⟩
  · have h := r.small
    unfold receiptTotal
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)]
    linarith only [h]
  · have h := r.large
    rw [le_div_iff₀ (by norm_num : (0:ℚ) < 10^6)]
    linarith only [h]

theorem m1_prices {guide : Guide} {F Y C G E D v : ℚ} (r : ReceiptCut guide F Y C G E D)
    (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002)
    (both : Ledger2752.charge S (largeBill (during bothRate)) ≤ v) :
    Ledger2752.Prices S (5713/4379 * (2786815191/10^6))
      (5713/4002 * receiptTotal F Y C G E) (5713/4002 * D) v := by
  have h := Ledger2752.ClosedHigh.screenedPricesAt S (by rw [hS]; norm_num)
    (m1_screened r S) (paired_candidate S hS) both
  rw [hS] at h
  exact h

/-- The three charges of item 9 and the conditional Deep of item 10, as one statement. -/
theorem m1_charges {guide : Guide} {F Y C G E D : ℚ} (r : ReceiptCut guide F Y C G E D)
    (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
    Ledger2752.charge S (smallBill pairedRate) ≤ 5713/4379 * (2786815191/10^6) ∧
      Ledger2752.charge S (smallBill deepRate) ≤ 5713/4002 * receiptTotal F Y C G E ∧
      Ledger2752.charge S (largeBill (during deepRate)) ≤ 5713/4002 * D := by
  have p := m1_prices r S hS (le_refl (Ledger2752.charge S (largeBill (during bothRate))))
  exact ⟨p.paired, p.ordinary, p.deep⟩

/-- The paired charge plus the small deep charge is at most `M1 l`. -/
theorem low_le_M1 {guide : Guide} {F Y C G E D : ℚ} (r : ReceiptCut guide F Y C G E D)
    (S : Ledger2752.Sheet) (hS : S.scale = 5713/4002) :
    Ledger2752.charge S (smallBill pairedRate) + Ledger2752.charge S (smallBill deepRate) ≤
      M1 (receiptTotal F Y C G E) := by
  obtain ⟨a, b, _⟩ := m1_charges r S hS
  unfold M1
  linarith only [a, b]

/-- The page's Excess and Mean totals with the common shift. -/
def excessTotal (SE l : ℚ) : ℚ := SE + M1 l
def meanTotal (SM l : ℚ) : ℚ := SM + M1 l

/-- The arithmetic step from the page's tests on `L = SE + M1 l` and `M = SM + M1 l` into the
hypotheses of `pageToWindow` (with `L` the page's `L`, so `a = L + z`, `d = B + P`, `Mp = M`), and
its conclusion. -/
theorem m1_window {SE SM l z B P : ℚ}
    (mean : meanTotal SM l / (5713/4002) ≤ 40000) (bp : B + P ≤ 3200)
    (tot : excessTotal SE l + z + B + P ≤ 22451) :
    (excessTotal SE l + z) + (B + P) ≤ Draw2754.cap ∧ B + P ≤ 3200 ∧
      meanTotal SM l / 10^6 ≤ 5713/4002 * 40000 / 10^6 :=
  Draw2754.pageToWindow (by norm_num) mean bp tot

/-- The same in closed form: the three tests on the exact ordinary totals. -/
theorem m1_window_iff (SE SM l z B P : ℚ) :
    (meanTotal SM l / (5713/4002) ≤ 40000 ↔ SM + M1 l ≤ 5713/4002 * 40000) ∧
      (excessTotal SE l + z + B + P ≤ 22451 ↔ SE + M1 l + z + B + P ≤ 22451) := by
  refine ⟨?_, Iff.rfl⟩
  unfold meanTotal
  rw [div_le_iff₀ (by norm_num : (0:ℚ) < 5713/4002)]
  constructor <;> intro h <;> linarith only [h]

/-- Non-vacuity: the receipt holds at the true costs, for every guide. -/
theorem receiptCut_exact (guide : Guide) :
    ReceiptCut guide (10^6 * tableCost (posted (netComputed guide) 26)) (totalCost tripleRows)
      (totalCost otherRows) (totalCost gapRows) (Edge.late * 10^6)
      (10^6 * largeBill (during deepRate)) :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Non-vacuity of `m1_prices`: a sheet at the candidate scale, the exact receipt and the exact
both charge satisfy every hypothesis at once. -/
theorem m1_satisfiable (guide : Guide) :
    ∃ (S : Ledger2752.Sheet) (F Y C G E D v : ℚ),
      S.scale = 5713/4002 ∧ ReceiptCut guide F Y C G E D ∧
        Ledger2752.charge S (largeBill (during bothRate)) ≤ v :=
  ⟨⟨5713/4002, 0, 0, 0, 0⟩, _, _, _, _, _, _, _, rfl, receiptCut_exact guide, le_rfl⟩

#print axioms charge_rescale
#print axioms paired_candidate
#print axioms paired_candidate_round
#print axioms m1_screened
#print axioms m1_prices
#print axioms m1_charges
#print axioms low_le_M1
#print axioms m1_window
#print axioms m1_window_iff
#print axioms receiptCut_exact
#print axioms m1_satisfiable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
