import Uniform2754HighSourceOrderedEventOrdForcedOcc
import Uniform2754HighSourceOrderedEventOrdZ3Zero
/-!
A first-occupied term has its own certificate (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdZ3Zero (branch bramcohen/amine-s1-OrdZ3Zero); OrdForcedOcc is already integrated.

`Z3_zero_first` says the gas with the first site zeroed differs from the gas by exactly the forced-occupied part, and `forced_E_le`,
`forced_O_le` bound that part.  Combined, the term `Z(A^k) - Z(A^(k+1))` of the once-only-flag decomposition is bounded by its own
certificate, with no subtraction of bounds:
* `first_term_E_le` : `(E(Z3 a (m+1) i) - E(Z3 b (m+1) i)) * (f i * f (i+1)) <= u a_i a_(i+1) th (i+2) * Pf f (m+1) i`,
* `first_term_O_le` : `(O2(Z3 a (m+1) i) - O2(Z3 b (m+1) i)) * f i <= a_i th (i+1) * Pf f (m+1) i`,
with `b = Function.update a i 0`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem first_term_E_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) (m i : ℕ) :
    ((Z3 u a (m + 1) i).1 - (Z3 u (Function.update a i 0) (m + 1) i).1) * (f i * f (i + 1)) ≤
      u * a i * a (i + 1) * th (i + 2) * Pf f (m + 1) i := by
  have h := (Z3_zero_first u a m i).1
  have h2 := forced_E_le hu ha hf hth hO hE m i
  have : (Z3 u a (m + 1) i).1 - (Z3 u (Function.update a i 0) (m + 1) i).1 = u * a i * (Z3 u a m (i + 1)).2.1 := by
    linarith
  rw [this]
  exact h2

theorem first_term_O_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) (m i : ℕ) :
    ((Z3 u a (m + 1) i).2.2 - (Z3 u (Function.update a i 0) (m + 1) i).2.2) * f i ≤
      a i * th (i + 1) * Pf f (m + 1) i := by
  have h := (Z3_zero_first u a m i).2.2
  have h2 := forced_O_le hu ha hf hth hO hE m i
  have : (Z3 u a (m + 1) i).2.2 - (Z3 u (Function.update a i 0) (m + 1) i).2.2 = a i * (Z3 u a m (i + 1)).2.2 := by
    linarith
  rw [this]
  exact h2

#print axioms first_term_E_le
#print axioms first_term_O_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
