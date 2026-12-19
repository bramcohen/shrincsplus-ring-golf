import Uniform2754HighSourceOrderedEventE1
/-!
Row conditions: the rates are usable and the first-order weights are nonnegative (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`row_ok` : for one row (`q`, `r`) with `0 <= w_t <= 1/8` (`w_t = q * r t`), `F 46 = w_46 > 0`, `F t = (w_t + F (t+1))^2` for `t < 46` and the dummy value `F t = 1/4` after the horizon:
* `0 < F t <= 1/4` for every `t`,
* `RatesOK q r F`,
* `a_t = (F t)^-1 - 1 >= 0` and `b_t = (w_t + F (t+1))^-1 - 1 >= 0` for every `t`.
The hypothesis `w_t <= 1/8` is the per-row check (the largest rate is `q * 1/1025` with `q <= 29`, i.e. below `0.03`).
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem F_bounds (q : ℚ) (r F : ℕ → ℚ) (hw : ∀ t, 0 ≤ q * r t ∧ q * r t ≤ 1 / 8)
    (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    (hpos : 0 < q * r 46) :
    ∀ n t, t + n = 46 → 0 < F t ∧ F t ≤ 1 / 4 := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have : t = 46 := by omega
    subst this
    rw [h46]
    exact ⟨hpos, by linarith [(hw 46).2]⟩
  | succ n ih =>
    intro t ht
    have hlt : t < 46 := by omega
    obtain ⟨h1, h2⟩ := ih (t + 1) (by omega)
    rw [hF t hlt]
    obtain ⟨w0, w1⟩ := hw t
    refine ⟨by positivity, ?_⟩
    have hk0 : 0 ≤ q * r t + F (t + 1) := by linarith
    have hk1 : q * r t + F (t + 1) ≤ 3 / 8 := by linarith
    nlinarith

theorem row_ok (q : ℚ) (r F : ℕ → ℚ) (hw : ∀ t, 0 ≤ q * r t ∧ q * r t ≤ 1 / 8)
    (h46 : F 46 = q * r 46) (hF : ∀ t, t < 46 → F t = (q * r t + F (t + 1)) ^ 2)
    (hpos : 0 < q * r 46) (hbig : ∀ t, 46 < t → F t = 1 / 4) :
    (∀ t, 0 < F t ∧ F t ≤ 1 / 4) ∧ RatesOK q r F ∧
      (∀ t, 0 ≤ (F t)⁻¹ - 1) ∧ (∀ t, 0 ≤ (q * r t + F (t + 1))⁻¹ - 1) := by
  have hb : ∀ t, 0 < F t ∧ F t ≤ 1 / 4 := by
    intro t
    by_cases ht : t ≤ 46
    · exact F_bounds q r F hw h46 hF hpos (46 - t) t (by omega)
    · rw [hbig t (by omega)]
      norm_num
  have hk : ∀ t, 0 < q * r t + F (t + 1) ∧ q * r t + F (t + 1) ≤ 3 / 8 := by
    intro t
    obtain ⟨a0, a1⟩ := hb (t + 1)
    obtain ⟨w0, w1⟩ := hw t
    exact ⟨by linarith, by linarith⟩
  refine ⟨hb, ⟨fun t => (hw t).1, fun t => (hb t).1.le, fun t => (hk t).1.ne'⟩, ?_, ?_⟩
  · intro t
    obtain ⟨a0, a1⟩ := hb t
    have : 1 ≤ (F t)⁻¹ := by
      rw [← one_div, le_div_iff₀ a0]
      linarith
    linarith
  · intro t
    obtain ⟨a0, a1⟩ := hk t
    have : 1 ≤ (q * r t + F (t + 1))⁻¹ := by
      rw [← one_div, le_div_iff₀ a0]
      linarith
    linarith

#print axioms row_ok
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
