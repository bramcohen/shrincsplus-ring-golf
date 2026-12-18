import Uniform2754HighSourceOrderedEventSpecialLink
/-!
L1 of the ordinary side of the ordered cover: the ordinary pairs factor out of the history weight.
No `sorry`.  Additive.  Imports `...OrderedEventSpecialLink`.

The weight `HW` of a history carries, at every date but the last, the factor
`(1 + b)^pairsOf (slice ∪ roots)`.  By `pairsOf_split` the exponent is the number of pairs with a
root endpoint plus the number of ordinary pairs, so the ordinary pairs come out as one factor.

* `HWr n t T h` : the root-pairs-only weight, `HW` with `rootPairs (roots t) T` in place of
  `pairsOf (T ∪ roots t)` at every date.
* `ordW roots b n t T h` : the product over the dates `t, ..., t + n - 1` of
  `(1 + b date)^ordPairs (roots date) (slice of that date)` (no factor at the last date, as in `HW`).
* `ordCount roots n t T h` : the number of ordinary pairs of the history, summed over the same dates.
* `HW_eq_ordW_mul` (**L1**) : `HW n t T h = ordW roots b n t T h * HWr n t T h`, for every history
  (connected or not), by induction on `n` as in `GC_eq_sum` / `GCs_eq_sum`.
* `ordW_eq_pow` : for a rate `b` that is the constant `β` on the dates used, `ordW = (1 + β)^ordCount`,
  so `HW = (1 + β)^ordCount * HWr` (`HW_eq_pow_mul`).
* `ordCount_succ_eq_sum` : `ordCount` as the first slice's count plus a sum over `Fin n`.
* `ordCount_of_spec`, `HW_eq_HWr_of_spec` : a special history has no ordinary pair, so `HW = HWr`.
* `one_le_ordW`, `HWr_nonneg`, `HWr_le_HW` : signs, for the comparison with the special part.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The root-pairs-only weight of a history: `HW` with every ordinary pair's factor removed. -/
def HWr (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    (n : ℕ) → ℕ → Finset Site → (Fin n → Finset Site) → ℚ
  | 0, t, T, _ => if T ⊆ roots t then (1 + a t) ^ (T ∩ roots t).card else 0
  | n + 1, t, T, h => (1 + a t) ^ (T ∩ roots t).card *
      ((1 + b t) ^ rootPairs (roots t) T *
      if h 0 ⊆ kids (T ∪ roots t) ∧ coreOK (roots t) T (h 0) then
        (F (t + 1) / (q * r t + F (t + 1))) ^ (h 0).card *
          HWr q r F roots a b n (t + 1) (h 0) (Fin.tail h)
      else 0)

/-- The factor of the ordinary pairs of a history: one `(1 + b)` per ordinary pair, at its date. -/
def ordW (roots : ℕ → Finset Site) (b : ℕ → ℚ) :
    (n : ℕ) → ℕ → Finset Site → (Fin n → Finset Site) → ℚ
  | 0, _, _, _ => 1
  | n + 1, t, T, h => (1 + b t) ^ ordPairs (roots t) T * ordW roots b n (t + 1) (h 0) (Fin.tail h)

/-- The number of ordinary pairs of a history, summed over the dates that carry a `b` factor. -/
def ordCount (roots : ℕ → Finset Site) :
    (n : ℕ) → ℕ → Finset Site → (Fin n → Finset Site) → ℕ
  | 0, _, _, _ => 0
  | n + 1, t, T, h => ordPairs (roots t) T + ordCount roots n (t + 1) (h 0) (Fin.tail h)

section L1
variable (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)

/-- **L1.**  The weight of a history is the factor of its ordinary pairs times its
root-pairs-only weight. -/
theorem HW_eq_ordW_mul :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      HW q r F roots a b n t T h = ordW roots b n t T h * HWr q r F roots a b n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T h
    simp only [HW, HWr, ordW, one_mul]
  | succ n ih =>
    intro t T h
    simp only [HW, HWr, ordW]
    rw [pairsOf_split (roots t) T, pow_add]
    by_cases hc : h 0 ⊆ kids (T ∪ roots t) ∧ coreOK (roots t) T (h 0)
    · rw [if_pos hc, if_pos hc, ih (t + 1) (h 0) (Fin.tail h)]
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- With a rate equal to `β` on the dates `t, ..., t + n - 1`, the ordinary factor is
`(1 + β)^(number of ordinary pairs)`. -/
theorem ordW_eq_pow (β : ℚ) :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      (∀ i, i < n → b (t + i) = β) →
      ordW roots b n t T h = (1 + β) ^ ordCount roots n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T h _
    simp only [ordW, ordCount, pow_zero]
  | succ n ih =>
    intro t T h hb
    have h0 : b t = β := by
      have := hb 0 (Nat.succ_pos n)
      rwa [Nat.add_zero] at this
    have hrest : ∀ i, i < n → b (t + 1 + i) = β := by
      intro i hi
      have := hb (i + 1) (Nat.succ_lt_succ hi)
      have e : t + (i + 1) = t + 1 + i := by omega
      rwa [e] at this
    simp only [ordW, ordCount]
    rw [ih (t + 1) (h 0) (Fin.tail h) hrest, h0, pow_add]

/-- **L1, constant rate.**  `HW = (1 + β)^(number of ordinary pairs) * (root-pairs-only weight)`. -/
theorem HW_eq_pow_mul (β : ℚ) (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site)
    (hb : ∀ i, i < n → b (t + i) = β) :
    HW q r F roots a b n t T h =
      (1 + β) ^ ordCount roots n t T h * HWr q r F roots a b n t T h := by
  rw [HW_eq_ordW_mul q r F roots a b n t T h, ordW_eq_pow roots b β n t T h hb]

/-- The count as a sum over dates: the first slice, then the slices `h 0, ..., h (n - 1)`
(the last slice `h n` carries no pair factor). -/
theorem ordCount_succ_eq_sum :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin (n + 1) → Finset Site),
      ordCount roots (n + 1) t T h =
        ordPairs (roots t) T +
          ∑ i : Fin n, ordPairs (roots (t + 1 + i.val)) (h i.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro t T h
    simp only [ordCount, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    intro t T h
    have hstep : ordCount roots (n + 1 + 1) t T h =
        ordPairs (roots t) T + ordCount roots (n + 1) (t + 1) (h 0) (Fin.tail h) := by
      simp only [ordCount]
    rw [hstep, ih (t + 1) (h 0) (Fin.tail h), Fin.sum_univ_succ]
    have e0 : ordPairs (roots (t + 1 + (0 : Fin (n + 1)).val)) (h (0 : Fin (n + 1)).castSucc) =
        ordPairs (roots (t + 1)) (h 0) := by
      simp
    have es : ∀ i : Fin n,
        ordPairs (roots (t + 1 + 1 + i.val)) (Fin.tail h i.castSucc) =
          ordPairs (roots (t + 1 + i.succ.val)) (h i.succ.castSucc) := by
      intro i
      have e1 : t + 1 + 1 + i.val = t + 1 + i.succ.val := by
        simp only [Fin.val_succ]; omega
      have e2 : Fin.tail h i.castSucc = h i.succ.castSucc := by
        simp only [Fin.tail, Fin.succ_castSucc]
      rw [e1, e2]
    rw [e0, Finset.sum_congr rfl (fun i _ => es i)]

/-- A special history has no ordinary pair. -/
theorem ordCount_of_spec :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      SpecH roots t n T h → ordCount roots n t T h = 0 := by
  intro n
  induction n with
  | zero =>
    intro t T h _
    simp only [ordCount]
  | succ n ih =>
    intro t T h hs
    obtain ⟨h0, hall⟩ := hs
    have hsub : SpecH roots (t + 1) n (h 0) (Fin.tail h) := by
      refine ⟨?_, fun j => ?_⟩
      · have := hall 0
        simpa using this
      · have := hall j.succ
        have e : t + 1 + (j.succ : Fin (n + 1)).val = t + 1 + 1 + j.val := by
          simp only [Fin.val_succ]; omega
        rw [e] at this
        exact this
    simp only [ordCount]
    rw [h0, ih (t + 1) (h 0) (Fin.tail h) hsub]

/-- The ordinary factor of a special history is one. -/
theorem ordW_of_spec :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      SpecH roots t n T h → ordW roots b n t T h = 1 := by
  intro n
  induction n with
  | zero =>
    intro t T h _
    simp only [ordW]
  | succ n ih =>
    intro t T h hs
    obtain ⟨h0, hall⟩ := hs
    have hsub : SpecH roots (t + 1) n (h 0) (Fin.tail h) := by
      refine ⟨?_, fun j => ?_⟩
      · have := hall 0
        simpa using this
      · have := hall j.succ
        have e : t + 1 + (j.succ : Fin (n + 1)).val = t + 1 + 1 + j.val := by
          simp only [Fin.val_succ]; omega
        rw [e] at this
        exact this
    simp only [ordW]
    rw [h0, ih (t + 1) (h 0) (Fin.tail h) hsub, pow_zero, one_mul]

/-- On a special history the weight is the root-pairs-only weight. -/
theorem HW_eq_HWr_of_spec (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site)
    (hs : SpecH roots t n T h) :
    HW q r F roots a b n t T h = HWr q r F roots a b n t T h := by
  rw [HW_eq_ordW_mul q r F roots a b n t T h, ordW_of_spec roots b n t T h hs, one_mul]

/-- The ordinary factor is at least one. -/
theorem one_le_ordW (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site), 1 ≤ ordW roots b n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T h
    simp only [ordW]
    exact le_rfl
  | succ n ih =>
    intro t T h
    simp only [ordW]
    have h1 : (1 : ℚ) ≤ (1 + b t) ^ ordPairs (roots t) T :=
      one_le_pow₀ (by linarith [hb t])
    have h2 := ih (t + 1) (h 0) (Fin.tail h)
    calc (1 : ℚ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (1 + b t) ^ ordPairs (roots t) T * ordW roots b n (t + 1) (h 0) (Fin.tail h) :=
        mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)

end L1

theorem HWr_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    ∀ (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site),
      0 ≤ HWr q r F roots a b n t T h := by
  intro n
  induction n with
  | zero =>
    intro t T h
    simp only [HWr]
    split_ifs
    · exact pow_nonneg (by linarith [ha t]) _
    · exact le_rfl
  | succ n ih =>
    intro t T h
    simp only [HWr]
    refine mul_nonneg (pow_nonneg (by linarith [ha t]) _)
      (mul_nonneg (pow_nonneg (by linarith [hb t]) _) ?_)
    split_ifs
    · exact mul_nonneg (pow_nonneg (div_nonneg (hr.hF _) (hr.hκ0 t)) _) (ih _ _ _)
    · exact le_rfl

/-- Removing the ordinary factors can only lower the weight. -/
theorem HWr_le_HW {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (n t : ℕ) (T : Finset Site) (h : Fin n → Finset Site) :
    HWr q r F roots a b n t T h ≤ HW q r F roots a b n t T h := by
  rw [HW_eq_ordW_mul q r F roots a b n t T h]
  have h1 := one_le_ordW roots b hb n t T h
  have h2 := HWr_nonneg hr roots ha hb n t T h
  calc HWr q r F roots a b n t T h = 1 * HWr q r F roots a b n t T h := (one_mul _).symm
    _ ≤ ordW roots b n t T h * HWr q r F roots a b n t T h := mul_le_mul_of_nonneg_right h1 h2

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
