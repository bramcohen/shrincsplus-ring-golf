import Uniform2754HeaderWindows

/-! The window budget as pure arithmetic (CandidateObligations, item 15).

`HeaderWindows` has the pool `cap = 22451` and the heavy-load bound `3200`:
* `poolCost`: for `1 <= r`, `a + b <= cap` and `b <= 3200`, `(r*a + r*r*b)/10^6 <= pooled r`;
* `windowSchedule`: for every one of the nine rows `(w, r)` of `AllRows.rows`:
  `1 <= r <= 3114/1000`, the mean-plus-pool bound against `Cap.F w`, and
  `r*40000 + r*r*3200 + 1 <= 160000`.

`windowBudget` states both for all nine rows at once with the quantities as parameters: the
mean `M` of the price against the scale (`M <= r * 40000 / 10^6`, i.e. `M / s <= 40000` in the
units of the page), the regular part `a` and the heavy part `d` with `a + d <= 22451` and
`d <= 3200`.  The conclusion is the pooled bound `(r*a + r*r*d)/10^6 <= pooled r` together with the
three facts of `windowSchedule`, so that `window` applies at each of the nine rows with no further
arithmetic.  Nothing is proved here that is not in `HeaderWindows`; the nine rows are `AllRows.rows`. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
set_option autoImplicit false
noncomputable section

theorem windowBudget (w : Row) (r : ℚ) (h : (w, r) ∈ AllRows.rows) {a d M : ℚ}
    (total : a + d ≤ cap) (hd : d ≤ 3200) (mean : M ≤ r * 40000 / 10^6) :
    (r * a + r * r * d) / 10^6 ≤ pooled r ∧ M ≤ r * 40000 / 10^6 ∧
      (1 ≤ r ∧ r ≤ 3114/1000 ∧
        (r * 40000 / 10^6 + pooled r) / 2^127 + Cap.F w ≤ (acceptance/2) * (1/2/normalizer) ∧
        r * 40000 + r * r * 3200 + 1 ≤ 160000) := by
  obtain ⟨lo, hi, pool, last⟩ := windowSchedule w r h
  exact ⟨poolCost lo total hd, mean, lo, hi, pool, last⟩

#print axioms windowBudget

/-! The letters of the page and the scale (CandidateReceiptMap, E3 and E4).

Identification (E3).  The page has `M/s <= 40000`, `B/s <= 3200`, `B + P <= 3200` and
`L + z + B + P <= 22451`.  `windowBudget` has `a + d <= cap` (`cap = 22451`), `d <= 3200` and
`M <= r * 40000 / 10^6`.  The map is `d = B + P`, `a = L + z`, `r = s`, and `M = Mp / 10^6` where
`Mp` is the page's mean in page units.  `pageToWindow` proves page four implies Lean three.  The
clause `B/s <= 3200` is not needed: it is implied by `B + P <= 3200` when `B >= 0`, `P >= 0` and
`1 <= s`, and no hypothesis of `windowBudget` is about `B` alone.

Scale (E4).  `s = K/4002 = 1.4275` is not one of the nine rates.  Everything `windowBudget`
bounds is monotone in `r`: `pooled` for `1 <= r` (`pooled_mono`), the mean cap `r * 40000 / 10^6`,
and `(r*a + r*r*d)/10^6` for `a, d >= 0` (`cost_mono`).  So the row `r = 1.464` dominates every
scale `s` with `1 <= s <= 1.464`, in particular `1.4275`, and `windowBudget_scale` gives the
pooled bound at `s` itself, its comparison with the pool at `1.464`, and the whole
`windowBudget` conclusion at the row `1.464` from a mean bound at `s`.  The row `(w, 1.464)` is a
hypothesis of membership in `AllRows.rows`; no literal row is computed here. -/

theorem pageToWindow {Mp B P L z s : ℚ} (hs : 0 < s) (m : Mp / s ≤ 40000)
    (bp : B + P ≤ 3200) (tot : L + z + B + P ≤ 22451) :
    (L + z) + (B + P) ≤ cap ∧ B + P ≤ 3200 ∧ Mp / 10^6 ≤ s * 40000 / 10^6 := by
  have m' := (div_le_iff₀ hs).1 m
  refine ⟨?_, bp, ?_⟩
  · unfold cap
    linarith only [tot]
  · linarith only [m']

theorem pooled_mono {s r : ℚ} (h1 : 1 ≤ s) (h : s ≤ r) : pooled s ≤ pooled r := by
  unfold pooled cap
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 10^6)]
  nlinarith only [mul_nonneg (sub_nonneg.2 h) (by linarith only [h1, h] : (0:ℚ) ≤ r + s - 1), h]

theorem cost_mono {s r a d : ℚ} (hs : 0 ≤ s) (h : s ≤ r) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (s * a + s * s * d) / 10^6 ≤ (r * a + r * r * d) / 10^6 := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 10^6)]
  nlinarith only [mul_nonneg (sub_nonneg.2 h) ha,
    mul_nonneg (mul_nonneg (sub_nonneg.2 h) (by linarith only [hs, h] : (0:ℚ) ≤ r + s)) hd]

theorem windowBudget_scale (w : Row) (s : ℚ) (h1 : 1 ≤ s) (hs : s ≤ 1464/1000)
    (h : (w, (1464/1000 : ℚ)) ∈ AllRows.rows) {a d M : ℚ} (ha : 0 ≤ a) (hd0 : 0 ≤ d)
    (total : a + d ≤ cap) (hd : d ≤ 3200) (mean : M ≤ s * 40000 / 10^6) :
    (s * a + s * s * d) / 10^6 ≤ pooled s ∧ pooled s ≤ pooled (1464/1000) ∧
      (s * a + s * s * d) / 10^6 ≤ (1464/1000 * a + 1464/1000 * (1464/1000) * d) / 10^6 ∧
      ((1464/1000 * a + 1464/1000 * (1464/1000) * d) / 10^6 ≤ pooled (1464/1000) ∧
        M ≤ 1464/1000 * 40000 / 10^6 ∧
        (1 ≤ (1464/1000 : ℚ) ∧ (1464/1000 : ℚ) ≤ 3114/1000 ∧
          (1464/1000 * 40000 / 10^6 + pooled (1464/1000)) / 2^127 + Cap.F w ≤
            (acceptance/2) * (1/2/normalizer) ∧
          (1464/1000 : ℚ) * 40000 + 1464/1000 * (1464/1000) * 3200 + 1 ≤ 160000)) := by
  have mean' : M ≤ 1464/1000 * 40000 / 10^6 := by linarith only [mean, hs]
  exact ⟨poolCost h1 total hd, pooled_mono h1 hs,
    cost_mono (by linarith only [h1]) hs ha hd0,
    windowBudget w (1464/1000) h total hd mean'⟩

#print axioms pageToWindow
#print axioms pooled_mono
#print axioms cost_mono
#print axioms windowBudget_scale
end
end Short2755.Primary.RootGame.Alias29.Draw2754
