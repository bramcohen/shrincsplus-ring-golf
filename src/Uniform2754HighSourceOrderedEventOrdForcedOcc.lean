import Uniform2754HighSourceOrderedEventOrdRunGas4
/-!
Certificate for a forced-occupied first site (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Imports OrdRunGas4 (which has Z3_nonneg and imports OrdRunGas2).

In the recursion `Z3 u a (m + 1) i`, the part of the gas that has the site `i` occupied is
* `E`-component : `u * a i * O1'`        (the rest `E'` is the site-`i`-empty part),
* `O1`-component: `a i * O2'`, `O2`-component: `a i * O2'`          (always occupied),
where primes are the components of `Z3 u a m (i + 1)`.  Under the certificate hypotheses of `Z3_le` these forced-occupied parts have
their own bounds in terms of `Pf f (m + 1) i`, which is what the first-occupied-site decomposition of the once-only flag needs
(each forced-occupied term bounded by its own certificate, no subtraction).
* `forced_E_le`  : `(u a_i O1') * (f i * f (i+1)) <= u a_i a_(i+1) th (i+2) * Pf f (m+1) i`,
* `forced_O_le`  : `(a_i O2') * f i <= a_i th (i+1) * Pf f (m+1) i`,
* `forced_total_le` : the two pieces of the `E`-component add to `E <= Pf` (Z3_le) and the forced part is at most `E` itself.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem forced_E_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) (m i : ℕ) :
    (u * a i * (Z3 u a m (i + 1)).2.1) * (f i * f (i + 1)) ≤
      u * a i * a (i + 1) * th (i + 2) * Pf f (m + 1) i := by
  obtain ⟨_, _, _, _, h5, _⟩ := Z3_le hu ha hf hth hO hE m (i + 1)
  have hP : Pf f (m + 1) i = f i * Pf f m (i + 1) := rfl
  have hc : 0 ≤ u * a i := mul_nonneg hu (ha i)
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hc (le_trans zero_le_one (hf i)))
  rw [hP]
  nlinarith [h6]

theorem forced_O_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) (m i : ℕ) :
    (a i * (Z3 u a m (i + 1)).2.2) * f i ≤ a i * th (i + 1) * Pf f (m + 1) i := by
  obtain ⟨_, _, _, _, _, h6⟩ := Z3_le hu ha hf hth hO hE m (i + 1)
  have hP : Pf f (m + 1) i = f i * Pf f m (i + 1) := rfl
  have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (ha i) (le_trans zero_le_one (hf i)))
  rw [hP]
  nlinarith [h7]

theorem forced_total_le {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m i : ℕ) :
    u * a i * (Z3 u a m (i + 1)).2.1 ≤ (Z3 u a (m + 1) i).1 := by
  obtain ⟨h1, _, _⟩ := Z3_nonneg hu ha m (i + 1)
  have : (Z3 u a (m + 1) i).1 = (Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1 := rfl
  rw [this]
  linarith

#print axioms forced_E_le
#print axioms forced_O_le
#print axioms forced_total_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
