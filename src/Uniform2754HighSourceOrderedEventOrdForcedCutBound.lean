import Uniform2754HighSourceOrderedEventOrdZ3Term
/-!
The cut-at-an-occupied-site bound (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Stacked on OrdZ3Term (branch bramcohen/amine-s1-OrdZ3Term).

For an occupied cut site `c` (the first-occupied site `x_k` of the flag decomposition), the cycle term is `a_c` times the line gas that starts in the
occupied state and ends closed by `c` itself, which is the virtual end site of activity `1` forced occupied.  With the standard certificate
(`f e = 1` at the virtual site):
* `forced_cut_bound` : `O2 (Z3t u a (0,1,1) m i) <= th i * Pf f m i` when `i + m = e`, `a e = 1`, `f e = 1`;
* `first_term_cut_le` : `a_c * O2 (...) <= a_c * th i * Pf f m i` for `0 <= a_c`: the bound `Z_first_k <= a_c * th_0 * Pf` of the cut-at-`x_k` ruling.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem forced_cut_bound {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1))
    (e : ℕ) (hae : a e = 1) (hfe : f e = 1) (m i : ℕ) (hi : i + m = e) :
    (Z3t u a (0, 1, 1) m i).2.2 ≤ th i * Pf f m i :=
  Z3t_forced_end hu ha hf hth hO hE e hae (by rw [hfe]; exact hth (e + 1)) m i hi

theorem first_term_cut_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1))
    (e : ℕ) (hae : a e = 1) (hfe : f e = 1) (m i : ℕ) (hi : i + m = e) (c : ℚ) (hc : 0 ≤ c) :
    c * (Z3t u a (0, 1, 1) m i).2.2 ≤ c * (th i * Pf f m i) :=
  mul_le_mul_of_nonneg_left (forced_cut_bound hu ha hf hth hO hE e hae hfe m i hi) hc

#print axioms forced_cut_bound
#print axioms first_term_cut_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
