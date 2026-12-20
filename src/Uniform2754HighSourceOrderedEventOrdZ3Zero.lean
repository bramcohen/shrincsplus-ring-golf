import Uniform2754HighSourceOrderedEventOrdRunGas2
/-!
Zeroing one activity in the three-state run gas (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.  Imports OrdRunGas2 only.

The line-level form of "Z_first_k = Z(A^k) - Z(A^(k+1))": zeroing the activity at the first site `i` of the line removes exactly the
occupied-at-`i` part of the gas.
* `Z3_congr`   : `Z3 u a m i` depends only on `a` at the indices `i .. i + m - 1`.
* `Z3_zero_first` : with `b = Function.update a i 0`, componentwise
  `Z3 u a (m + 1) i = Z3 u b (m + 1) i + (u * a i * O1', a i * O2', a i * O2')` where `O1', O2'` are the components of `Z3 u a m (i + 1)`.
  So the difference is exactly the forced-occupied part used by `forced_E_le` / `forced_O_le`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem Z3_congr (u : ℚ) (a b : ℕ → ℚ) :
    ∀ m i, (∀ j, i ≤ j → j < i + m → a j = b j) → Z3 u a m i = Z3 u b m i := by
  intro m
  induction m with
  | zero => intro i _; rfl
  | succ m ih =>
    intro i h
    have e : ∀ c : ℕ → ℚ, Z3 u c (m + 1) i =
        ((Z3 u c m (i + 1)).1 + u * c i * (Z3 u c m (i + 1)).2.1, c i * (Z3 u c m (i + 1)).2.2,
          (Z3 u c m (i + 1)).1 + c i * (Z3 u c m (i + 1)).2.2) := fun c => rfl
    have h0 : a i = b i := h i le_rfl (by omega)
    have h1 : Z3 u a m (i + 1) = Z3 u b m (i + 1) :=
      ih (i + 1) (fun j hj1 hj2 => h j (by omega) (by omega))
    rw [e a, e b, h0, h1]

theorem Z3_zero_first (u : ℚ) (a : ℕ → ℚ) (m i : ℕ) :
    (Z3 u a (m + 1) i).1 = (Z3 u (Function.update a i 0) (m + 1) i).1 + u * a i * (Z3 u a m (i + 1)).2.1 ∧
    (Z3 u a (m + 1) i).2.1 = (Z3 u (Function.update a i 0) (m + 1) i).2.1 + a i * (Z3 u a m (i + 1)).2.2 ∧
    (Z3 u a (m + 1) i).2.2 = (Z3 u (Function.update a i 0) (m + 1) i).2.2 + a i * (Z3 u a m (i + 1)).2.2 := by
  have e : ∀ c : ℕ → ℚ, Z3 u c (m + 1) i =
      ((Z3 u c m (i + 1)).1 + u * c i * (Z3 u c m (i + 1)).2.1, c i * (Z3 u c m (i + 1)).2.2,
        (Z3 u c m (i + 1)).1 + c i * (Z3 u c m (i + 1)).2.2) := fun c => rfl
  have hc : Z3 u (Function.update a i 0) m (i + 1) = Z3 u a m (i + 1) :=
    Z3_congr u _ _ m (i + 1) (fun j hj _ => Function.update_of_ne (by omega) 0 a)
  have h0 : Function.update a i 0 i = 0 := Function.update_self i 0 a
  rw [e a, e (Function.update a i 0), hc, h0]
  refine ⟨?_, ?_, ?_⟩ <;> simp

#print axioms Z3_congr
#print axioms Z3_zero_first
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
