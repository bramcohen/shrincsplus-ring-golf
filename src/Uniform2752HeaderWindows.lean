import Uniform2754DrawPrice
import Alias29Fund
/-! Parametric twin of `Uniform2754HeaderWindows`.  Every pinned numeral (22451, 3200, 40000, 160000, the ratio, the
acceptance, the nine-row schedule) is a field of `WindowSheet` or a hypothesis `WindowSheet.Rows`.  The definitions
`cutoff`, `meanCap`, `pooled`, `available` and the proofs of `poolCost`, `window` are those of the 2,754 file;
`windowSchedule` (a `decide +kernel` over the nine rows) becomes the hypothesis `Rows`, to be discharged at the 2,752
instance.  UNTESTED (no toolchain). -/
namespace Short2755.Primary.RootGame.Alias29.Draw2752P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

/-- Numbers of the window ledger: `cap` pool (22451), `heavyCap` the high-part bound (3200), `linCap` the mean bound
(40000), `sumCap` the schedule bound (160000), `ratio` and `acceptance` of the draw price, `allowance` per query count. -/
structure WindowSheet where
  cap : ℚ
  heavyCap : ℚ
  linCap : ℚ
  sumCap : ℚ
  ratio : ℚ
  acceptance : ℚ
  allowance : ℕ → ℚ

namespace WindowSheet

def cutoff (W : WindowSheet) : ℚ := W.ratio * Moment.width
def meanCap (W : WindowSheet) (r : ℚ) : ℚ := max (base - W.cutoff) (r * W.linCap / 10^6)
def pooled (W : WindowSheet) (r : ℚ) : ℚ := (W.cap * r + W.heavyCap * (r*r - r)) / 10^6
def normalizer (W : WindowSheet) : ℚ := W.acceptance * 2^127

def available (W : WindowSheet) (w : Row) (r : ℚ) : ℚ :=
  W.pooled r + shift W.cutoff (W.meanCap r) + Cap.F w * 2^127

/-- What `windowSchedule` proved at the nine rows of 2,754, as a hypothesis at the sheet. -/
def Rows (W : WindowSheet) : Prop :=
  ∀ (w : Row) (r : ℚ), (w, r) ∈ AllRows.rows →
    1 ≤ r ∧ r ≤ 3114/1000 ∧
    (r * W.linCap / 10^6 + W.pooled r) / 2^127 + Cap.F w ≤ (W.acceptance/2) * (1/2/W.normalizer) ∧
    r * W.linCap + r * r * W.heavyCap + 1 ≤ W.sumCap

theorem windowSchedule {W : WindowSheet} (hW : W.Rows) (w : Row) (r : ℚ) (h : (w, r) ∈ AllRows.rows) :
    1 ≤ r ∧ r ≤ 3114/1000 ∧
    (r * W.linCap / 10^6 + W.pooled r) / 2^127 + Cap.F w ≤ (W.acceptance/2) * (1/2/W.normalizer) ∧
    r * W.linCap + r * r * W.heavyCap + 1 ≤ W.sumCap :=
  hW w r h

theorem poolCost (W : WindowSheet) {r a b : ℚ} (hr : 1 ≤ r) (sum : a + b ≤ W.cap) (high : b ≤ W.heavyCap) :
    (r*a + r*r*b)/10^6 ≤ W.pooled r := by
  unfold pooled
  have pos := mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hr)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left sum (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left high pos]

theorem cutoff_pos {W : WindowSheet} (hr : 0 < W.ratio) : 0 < W.cutoff := by
  unfold cutoff
  exact mul_pos hr (by norm_num [Moment.width])

theorem shift_nn {W : WindowSheet} (hr : 0 < W.ratio) (m : ℚ) : 0 ≤ shift W.cutoff m := by
  have hc := cutoff_pos hr
  unfold Moment.shift
  exact div_nonneg (add_nonneg (by positivity) (sq_nonneg _)) (by linarith)

/-- The pooled term plus the row term sits below `available` (was `pooled_le_available` in `FinalPWindow3`). -/
theorem pooled_le_available {W : WindowSheet} (hr : 0 < W.ratio) (w : Row) (r : ℚ) :
    W.pooled r + Cap.F w * 2^127 ≤ W.available w r := by
  have hs := shift_nn (W := W) hr (W.meanCap r)
  unfold available
  linarith only [hs]

theorem window (W : WindowSheet) (hW : W.Rows) (hr : 0 < W.ratio)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    {a d : ℚ} (total : a+d ≤ W.cap) (hd : d ≤ W.heavyCap)
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r * W.linCap / 10^6)
    (joint : pairs μ (lit W.cutoff x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit W.cutoff x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill W.cutoff x) + z ≤ r*a/10^6)
    (heavy : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + W.available w r/2^127 := by
  obtain ⟨lo,_,_,_⟩ := windowSchedule hW w r h
  have limit := poolCost W lo total hd
  have bound : μ.ev (sumAt x) ≤ W.meanCap r := mean.trans (le_max_right _ _)
  apply (measured μ W.cutoff x (cutoff_pos hr) nn (W.meanCap r) bound joint mx other z point).trans
  unfold available
  linarith only [regular,heavy,limit]

#print axioms windowSchedule
#print axioms poolCost
#print axioms pooled_le_available
#print axioms window
end WindowSheet
end
end Short2755.Primary.RootGame.Alias29.Draw2752P
