import Uniform2754HighSourceOrderedEventOrdRunGas5
/-!
The exact-line cut bound of the one-date step, from `Z3_le`.  DRAFT, UNTESTED (not built).  No `sorry`.
Additive, new names.  Stacked on `OrdRunGas5`.

Dan's corrected cycle cut: cut the cycle at one orphan-only site `c - 1` (activity `c0`).  With `line` = the other `m` sites and the
virtual site of activity `1` appended (index `i + m` of the activity function `a`), the cycle gas is
`E(line) + c0 * O2(line ++ [1])`.  With a `Z3_le` certificate on the extended list (`m + 1` sites from `i`):

* `exact_line_le` : `(Z3 m i).1 + c0 * (Z3 (m+1) i).2.2 <= (1 + c0 * th i) * Pf f (m+1) i`   (`0 <= c0`).

Proof: `E(line) <= E(line ++ [x])` (`Z3_mono_len`) `<= Pf` (`Z3_le`), and `O2 <= th i * Pf`.  This is the bracket `1 + a_(c-1) th_c`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem exact_line_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i) (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) (m i : ℕ) {c0 : ℚ}
    (hc : 0 ≤ c0) :
    (Z3 u a m i).1 + c0 * (Z3 u a (m + 1) i).2.2 ≤ (1 + c0 * th i) * Pf f (m + 1) i := by
  obtain ⟨_, _, _, hE1, _, hO2⟩ := Z3_le hu ha hf hth hO hE (m + 1) i
  have hmono := (Z3_mono_len hu ha m i).1
  calc (Z3 u a m i).1 + c0 * (Z3 u a (m + 1) i).2.2
      ≤ Pf f (m + 1) i + c0 * (th i * Pf f (m + 1) i) :=
        add_le_add (hmono.trans hE1) (mul_le_mul_of_nonneg_left hO2 hc)
    _ = (1 + c0 * th i) * Pf f (m + 1) i := by ring

#print axioms exact_line_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
