import Uniform2754HighSourceOrderedEventOrdCertTable
/-!
The cut bound when the cut site has a small activity, without an end clause (danieljperry-c1).  Additive, new names.
No `sorry`.  No blanket Mathlib import.  Imports OrdCertTable (`cutB`, `Pf_eq_prod`, `Z3_le_rel`).

`Z3b_cut_le` needs `f_cut <= a_cut * th` at the cut site, impossible when the cut is a background site (`a_cut ~ 1e-5`
or `0`).  Here the cut-occupied gas with end weight `(u, 1, 1)` is bounded by the free gas with one virtual site of
activity `1` in place of the cut (`O2B_le_virtual`: end weight `(1, 0, 1)` after one site of activity `1` is
`(1, 1, 2) >= (u, 1, 1)`, and `Z3b` is monotone in the end weight, `Z3b_mono_base`).  `cutB_le_cert_small` then gives
`cutB <= Pf f 2048 0 * (1 + a_cut * th 0 * f 2048)` from the relative certificate conditions on the 2049 sites
(the 2048 sites after the cut, the virtual site, nothing beyond): at the virtual site `1 + th 2049 <= th 2048 * f 2048`
and at the site before it `f 2048 + u a th 2049 <= f 2047 f 2048`, so `f 2048` near `1` and `th 2049 = 1` work.
Also `Z3b_succ_last` (one recursion step at the last site) and `Z3b_congr`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The cut bound when the cut site has a small activity: no end clause -/

theorem Z3b_mono_base {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) {b b' : ℚ × ℚ × ℚ}
    (h1 : b.1 ≤ b'.1) (h2 : b.2.1 ≤ b'.2.1) (h3 : b.2.2 ≤ b'.2.2) :
    ∀ m i, (Z3b u a b m i).1 ≤ (Z3b u a b' m i).1 ∧ (Z3b u a b m i).2.1 ≤ (Z3b u a b' m i).2.1 ∧
      (Z3b u a b m i).2.2 ≤ (Z3b u a b' m i).2.2 := by
  intro m
  induction m with
  | zero => intro i; exact ⟨h1, h2, h3⟩
  | succ m ih =>
    intro i
    obtain ⟨e1, e2, e3⟩ := ih (i + 1)
    have hua : 0 ≤ u * a i := mul_nonneg hu (ha i)
    simp only [Z3b]
    refine ⟨?_, ?_, ?_⟩
    · exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 hua)
    · exact mul_le_mul_of_nonneg_left e3 (ha i)
    · exact add_le_add e1 (mul_le_mul_of_nonneg_left e3 (ha i))

/-- One recursion step at the last site: the end weight after `m + 1` sites is the end weight after `m` sites with the
site `i + m` folded in. -/
theorem Z3b_succ_last (u : ℚ) (a : ℕ → ℚ) (b : ℚ × ℚ × ℚ) :
    ∀ m i, Z3b u a b (m + 1) i =
      Z3b u a (b.1 + u * a (i + m) * b.2.1, a (i + m) * b.2.2, b.1 + a (i + m) * b.2.2) m i := by
  intro m
  induction m with
  | zero => intro i; simp [Z3b]
  | succ m ih =>
    intro i
    rw [Z3b, ih (i + 1), Nat.add_right_comm i 1 m]
    rfl

theorem Z3b_congr (u : ℚ) (b : ℚ × ℚ × ℚ) {a a' : ℕ → ℚ} :
    ∀ m i, (∀ j, i ≤ j → j < i + m → a j = a' j) → Z3b u a b m i = Z3b u a' b m i := by
  intro m
  induction m with
  | zero => intro i _; rfl
  | succ m ih =>
    intro i h
    have hi : a i = a' i := h i le_rfl (by omega)
    rw [Z3b, Z3b, ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega)), hi]

/-- The cut-occupied gas with end weight `(u, 1, 1)` is at most the free gas with one virtual site of activity `1`. -/
theorem O2B_le_virtual {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) (m i : ℕ) :
    (Z3b u a (u, 1, 1) m i).2.2 ≤ (Z3 u (Function.update a (i + m) 1) (m + 1) i).2.2 := by
  have ha' : ∀ j, 0 ≤ Function.update a (i + m) 1 j := by
    intro j
    by_cases h : j = i + m
    · subst h; simp
    · simp [Function.update_of_ne h, ha j]
  rw [← Z3b_std, Z3b_succ_last, Function.update_self]
  rw [Z3b_congr u _ m i (a := a) (a' := Function.update a (i + m) 1)
    (fun j _ hj => by rw [Function.update_of_ne]; omega)]
  have := (Z3b_mono_base hu ha' (b := (u, (1 : ℚ), (1 : ℚ))) (b' := (1 + u * 1 * 0, 1 * 1, 1 + 1 * 1))
    (by simp only [mul_one, mul_zero, add_zero]; exact hu1) (by simp) (by norm_num) m i).2.2
  exact this

/-- THE CUT BOUND WITHOUT AN END CLAUSE.  The line has the 2048 sites after the cut, then a virtual site of activity `1`
at index 2048 and nothing (activity `0`) beyond; the relative certificate conditions are required for `j <= 2048` with
these activities.  Then `cutB <= Pf f 2048 0 * (1 + a_cut * th 0 * f 2048)`.  For a cut at a background site, `f 2048`
and `th 2049` are free parameters near `1` and `2`, so nothing like `f <= a_cut * th` is needed. -/
theorem cutB_le_cert_small {u : ℚ} {act : ZMod 2049 → ℚ} {f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hact : ∀ v, 0 ≤ act v) (c : ZMod 2049)
    (hf : ∀ j, j ≤ 2049 → 1 ≤ f j) (hth : ∀ j, j ≤ 2050 → 1 ≤ th j)
    (hO : ∀ j : ℕ, j ≤ 2048 → 1 + (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) * th (j + 1) ≤
      th j * f j)
    (hE : ∀ j : ℕ, j ≤ 2048 → f (j + 1) + u * (if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0) *
      (if j + 1 < 2048 then act (c + ((j + 1 : ℕ) : ZMod 2049)) else if j + 1 = 2048 then 1 else 0) * th (j + 2) ≤
      f j * f (j + 1)) :
    cutB u act c ≤ Pf f 2048 0 * (1 + act (c - 1) * th 0 * f 2048) := by
  set A : ℕ → ℚ := fun k => act (c + (k : ZMod 2049)) with hA
  set A' : ℕ → ℚ := fun j => if j < 2048 then act (c + (j : ZMod 2049)) else if j = 2048 then 1 else 0 with hA'
  have hA0 : ∀ j, 0 ≤ A j := fun j => hact _
  have hA'0 : ∀ j, 0 ≤ A' j := by
    intro j
    simp only [hA']
    split_ifs
    · exact hact _
    · exact zero_le_one
    · exact le_rfl
  have hAA' : ∀ j, j < 2048 → A j = A' j := by
    intro j hj
    simp only [hA, hA', if_pos hj]
  have hO2 := O2B_le_virtual hu hu1 hA0 2048 0
  have hcg : Z3 u (Function.update A (0 + 2048) 1) 2049 0 = Z3 u A' 2049 0 := by
    rw [← Z3b_std, ← Z3b_std]
    apply Z3b_congr
    intro j _ hj
    by_cases h : j = 2048
    · subst h
      simp [hA']
    · rw [Function.update_of_ne (by omega)]
      have hj' : j < 2048 := by omega
      simp only [hA, hA', if_pos hj']
  rw [hcg] at hO2
  have hrel := Z3_le_rel hu hA'0 2049 0 (fun j _ hj => hf j (by omega)) (fun j _ hj => hth j (by omega))
    (fun j _ hj => hO j (by omega)) (fun j _ hj => hE j (by omega))
  have hrelE := Z3_le_rel hu hA'0 2048 0 (fun j _ hj => hf j (by omega)) (fun j _ hj => hth j (by omega))
    (fun j _ hj => hO j (by omega)) (fun j _ hj => hE j (by omega))
  have hcgE : Z3 u A 2048 0 = Z3 u A' 2048 0 := by
    rw [← Z3b_std, ← Z3b_std]
    apply Z3b_congr
    intro j _ hj
    exact hAA' j (by omega)
  have hPf : Pf f 2049 0 = Pf f 2048 0 * f 2048 := by
    rw [Pf_eq_prod, Pf_eq_prod, Finset.prod_range_succ]
  have hP0 := (Pf_pos_rel 2048 0 fun j _ hj => hf j (by omega)).le
  have hc1 := hact (c - 1)
  have hth0 := hth 0 (by omega)
  have hf8 := hf 2048 (by omega)
  unfold cutB O2B
  have hE1 : (Z3 u A 2048 0).1 ≤ Pf f 2048 0 := by rw [hcgE]; exact hrelE.1
  have hO1 : (Z3b u A (u, 1, 1) 2048 0).2.2 ≤ th 0 * (Pf f 2048 0 * f 2048) := by
    rw [← hPf]; exact hO2.trans hrel.2
  have h3 : act (c - 1) * (Z3b u A (u, 1, 1) 2048 0).2.2 ≤ act (c - 1) * (th 0 * (Pf f 2048 0 * f 2048)) :=
    mul_le_mul_of_nonneg_left hO1 hc1
  nlinarith [hE1, h3]

#print axioms O2B_le_virtual
#print axioms cutB_le_cert_small

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
