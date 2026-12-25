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
end
end Short2755.Primary.RootGame.Alias29.Draw2754
