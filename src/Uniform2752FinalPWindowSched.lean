import Uniform2754HeaderPWindows
import Uniform2752FinalPMeanCap
import Uniform2754DrawPScale

/-! Statement and proofs; built by the lead before landing.

Scan-point twins of `windowSchedule`, `poolCost` and `window` (Uniform2754HeaderWindows.lean:20-26, :27-33, :35-48), in
namespace `Draw2754P`, for a scan point `P : DigestP.Point` (`P.K = 29*P.h`).

* `windowRows`: items 1, 2, 4 of old `windowSchedule` (`1 <= r`, `r <= 3114/1000`, `r*40000 + r*r*3200 + 1 <= 160000`).
  They do not mention `K`; copied, nine-row `decide +kernel`.
* `windowSchedule`: all four items. Item 3 involved `acceptance`/`normalizer`; at a scan point it is the row-table cap
  `tighterMeanCapP` (Uniform2752FinalPMeanCap), so item 3 has THAT shape:
  `(r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) <= (Alt131.acc/2)*(1/2/scaled P)`
  (no `pooled` term; `Final2754P.scaled P = acceptance P * 2^127`). Hypotheses: `E : MeanCapEnds H` (item-15 style
  acceptance-interval endpoint check at the upper end `H`) and `hK : InScanH H P`.
* `poolCost`: the K-free pooling bound, for the parameters `cap`, `heavy` of `pooled cap heavy r` (old: `cap = 22451`,
  `heavy = 3200`).
* `window`: the moment window bound with `cutoff P`, `meanCap P lin r`, `available P cap heavy lin w r`. The old side
  condition `by decide +kernel` of `measured` is `0 < cutoff` (not the cap condition); it is proved from `ratio_pos P`
  and `Moment.width = 78/100`, so `window` needs no interval hypothesis.
* `window_5713`: the `K = 5713` instance (`InScan5713`, `meanCapEnds_5713`), at the old parameters
  `cap = 22451`, `heavy = 3200`, `lin = 40000`.

Constants that became functions of `P`: `cutoff P = ratio P * width`, `meanCap P`, `available P`, `scaled P`.
Literals not functions of `K`: `3114/1000`, `40000`, `3200`, `160000`, `10^6`, `2^127`, the nine rows, and `22451`, `3200`,
`40000` (now the parameters `cap`, `heavy`, `lin`, instantiated in `window_5713`).

Named hypotheses: `MeanCapEnds H` and `InScanH H P` (only in `windowSchedule`, `window_5713`).
Joint satisfiability: `meanCapEnds_5713 : MeanCapEnds 5713` is proved, and `InScanH 5713 P` holds for `P.K = 4379`
(any `P` with `4379 <= P.K <= 5713`). -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval
  (InScanH InScan5713 MeanCapEnds meanCapEnds_5713 tighterMeanCapP)
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

theorem windowRows (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    1 ≤ r ∧ r ≤ 3114/1000 ∧ r*40000 + r*r*3200 + 1 ≤ 160000 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem windowSchedule {H : ℕ} (E : MeanCapEnds H) (P : _root_.Alias29.U2754.DigestP.Point)
    (hK : InScanH H P) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    1 ≤ r ∧ r ≤ 3114/1000 ∧
    (r*40000/10^6 + 1/10^6)/2^127 + (r*r*3200/10^6/2^127 + Cap.F w) ≤
      (Alt131.acc/2)*(1/2/_root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.scaled P) ∧
    r*40000 + r*r*3200 + 1 ≤ 160000 := by
  obtain ⟨h1,h2,h4⟩ := windowRows w r h
  exact ⟨h1,h2,tighterMeanCapP E P hK w r h,h4⟩

theorem poolCost {cap heavy r a b : ℚ} (hr : 1 ≤ r) (sum : a + b ≤ cap) (high : b ≤ heavy) :
    (r*a + r*r*b)/10^6 ≤ pooled cap heavy r := by
  unfold pooled
  have pos := mul_nonneg (zero_le_one.trans hr) (sub_nonneg.mpr hr)
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left sum (zero_le_one.trans hr),
    mul_le_mul_of_nonneg_left high pos]

theorem cutoff_pos (P : _root_.Alias29.U2754.DigestP.Point) : 0 < cutoff P := by
  unfold cutoff
  exact mul_pos (ratio_pos P) (by norm_num [Moment.width])

theorem window {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h1 : 1 ≤ r)
    {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*lin/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + available P cap heavy lin w r/2^127 := by
  have limit := poolCost (heavy := heavy) h1 total hd
  have bound : μ.ev (sumAt x) ≤ meanCap P lin r := mean.trans (le_max_right _ _)
  apply (measured μ (cutoff P) x (cutoff_pos P) nn (meanCap P lin r) bound joint mx other z point).trans
  unfold available
  linarith only [regular,heavyB,limit]

/-- The `K = 5713` instance, at the old parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`. -/
theorem window_5713 {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (P : _root_.Alias29.U2754.DigestP.Point) (hK : InScan5713 P)
    (μ : Law I) (x : J → I → ℚ) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    {a d : ℚ} (total : a+d ≤ 22451) (hd : d ≤ 3200)
    (nn : ∀ j i, 0 ≤ x j i) (mean : μ.ev (sumAt x) ≤ r*40000/10^6)
    (joint : pairs μ (lit (cutoff P) x) ≤ (1+1/10^6)*(μ.ev (sumAt (lit (cutoff P) x)))^2)
    (mx other : I → ℚ) (z : ℚ)
    (point : ∀ i, mx i ≤ max Alt131.c ((∑ j, x j i)/2^127) + z/2^127 + other i)
    (regular : μ.ev (bill (cutoff P) x) + z ≤ r*a/10^6)
    (heavyB : μ.ev other ≤ r*r*d/10^6/2^127 + Cap.F w) :
    μ.ev mx ≤ Alt131.c + available P 22451 3200 40000 w r/2^127 :=
  window P 22451 3200 40000 μ x (windowSchedule meanCapEnds_5713 P hK w r h).1 total hd nn mean joint mx other z
    point regular heavyB

#print axioms windowRows
#print axioms windowSchedule
#print axioms poolCost
#print axioms cutoff_pos
#print axioms window
#print axioms window_5713
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
