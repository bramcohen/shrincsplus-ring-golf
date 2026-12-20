import Uniform2754HighSourceOrderedEventOrdRunGas5
/-!
The line gas with a general end weight, and the exact cut-occupied term (danieljperry-c1).
Additive, new names.  No `sorry`.  No blanket Mathlib import.

`Z3b u a b m i` is `Z3` with the end weight `b = (bE, bO1, bO2)` in place of `(1, 0, 1)`: the weight of the empty tail
by the state of the last site.  `lineWtB` is the configuration weight with the same end weight, `Z3bst_eq_sum` the sum
identity, `Z3b_std` and `lineWtB_std` the specialisations to `Z3` and `lineWt`.

THE EXACT CUT-OCCUPIED TERM.  In `cycWt l true` the cut site after the last site is occupied.  The virtual free site of
`Zcyc_le_cut` has a spurious empty branch (Amine: about a factor 12 on the deciding row).  The exact form has no virtual
site: `cycWt_true_le_B`, `Zcyc_true_le_B` give `a m * O2 (Z3b u a (u, 1, 1) m 0)`.  The end weight `(u, 1, 1)` says: if
the last site is empty, the cut starts a run (cost `u`; the run must go on at site `0`, which the bound relaxes); if the
last site is occupied the cut continues its run.  The only losses are `O1 <= O2` at site `0` in the first case and the
`u` of a fully occupied cycle.

THE CERTIFICATE, RELATIVE FORM.  `Z3b_le_rel` needs the certificate conditions only at the sites of the line and an end
condition at the first site beyond it; `Z3_le_rel` is `Z3_le` without conditions beyond the line, `Z3b_cut_le` is the
cut-occupied case: `O2 (Z3b (u, 1, 1) m i) <= th i * Pf f m i` under `f (i + m) <= a (i + m) * th (i + m + 1)`, where
`a (i + m)` is the activity of the cut site.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The line gas with a general end weight -/

/-- `Z3` with a general end weight `b = (bE, bO1, bO2)`: the weight of the empty tail by the state of the last site.
`Z3 = Z3b (1, 0, 1)`.  The end weight `(u, 1, 1)` is the exact cut-occupied term (the cut after the last site is occupied:
if the last site is empty the cut starts a run and costs `u`, otherwise it continues the run). -/
def Z3b (u : ℚ) (a : ℕ → ℚ) (b : ℚ × ℚ × ℚ) : ℕ → ℕ → ℚ × ℚ × ℚ
  | 0, _ => b
  | m + 1, i =>
    ((Z3b u a b m (i + 1)).1 + u * a i * (Z3b u a b m (i + 1)).2.1,
      a i * (Z3b u a b m (i + 1)).2.2,
      (Z3b u a b m (i + 1)).1 + a i * (Z3b u a b m (i + 1)).2.2)

theorem Z3b_std (u : ℚ) (a : ℕ → ℚ) : ∀ m i, Z3b u a (1, 0, 1) m i = Z3 u a m i := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; simp only [Z3b, Z3, ih]

/-- The component of `Z3b` selected by a state. -/
def Z3bst (u : ℚ) (a : ℕ → ℚ) (b : ℚ × ℚ × ℚ) (m i : ℕ) : St → ℚ
  | St.E => (Z3b u a b m i).1
  | St.O1 => (Z3b u a b m i).2.1
  | St.O2 => (Z3b u a b m i).2.2

/-- `lineWt` with a general end weight. -/
def lineWtB (u : ℚ) (a : ℕ → ℚ) (b : ℚ × ℚ × ℚ) : ℕ → St → List Bool → ℚ
  | _, St.E, [] => b.1
  | _, St.O1, [] => b.2.1
  | _, St.O2, [] => b.2.2
  | i, s, false :: l => if s = St.O1 then 0 else lineWtB u a b (i + 1) St.E l
  | i, s, true :: l => (if s = St.E then u else 1) * a i * lineWtB u a b (i + 1) (if s = St.E then St.O1 else St.O2) l

theorem lineWtB_std (u : ℚ) (a : ℕ → ℚ) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWtB u a (1, 0, 1) i s l = lineWt u a i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> rfl
  | cons c l ih =>
    intro i s
    cases c <;> cases s <;> simp only [lineWtB, lineWt, ih, reduceCtorEq, ↓reduceIte]

theorem Z3bst_eq_sum (u : ℚ) (a : ℕ → ℚ) (b : ℚ × ℚ × ℚ) :
    ∀ (m i : ℕ) (s : St), Z3bst u a b m i s = ∑ g : Fin m → Bool, lineWtB u a b i s (List.ofFn g) := by
  intro m
  induction m with
  | zero =>
    intro i s
    rw [Fintype.sum_unique]
    cases s <;> simp [Z3bst, Z3b, lineWtB]
  | succ m ih =>
    intro i s
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have e : ∀ (c : Bool) (g : Fin m → Bool),
        List.ofFn ((Fin.consEquiv fun _ => Bool) (c, g)) = c :: List.ofFn g := by
      intro c g
      rw [List.ofFn_succ]
      rfl
    simp only [e]
    have hE := ih (i + 1) St.E
    have hO1 := ih (i + 1) St.O1
    have hO2 := ih (i + 1) St.O2
    simp only [Z3bst] at hE hO1 hO2
    cases s <;> simp only [Z3bst, Z3b, lineWtB, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero, one_mul]
    · rw [hE, hO1, Finset.mul_sum, add_comm]
    · rw [hO2, Finset.mul_sum]
    · rw [hE, hO2, Finset.mul_sum, add_comm]

theorem lineWtB_mono {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) {b b' : ℚ × ℚ × ℚ}
    (h1 : b.1 ≤ b'.1) (h2 : b.2.1 ≤ b'.2.1) (h3 : b.2.2 ≤ b'.2.2) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWtB u a b i s l ≤ lineWtB u a b' i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simpa [lineWtB]
  | cons c l ih =>
    intro i s
    cases c <;> cases s <;> simp only [lineWtB, reduceCtorEq, ↓reduceIte, le_refl, one_mul]
    · exact ih _ _
    · exact ih _ _
    · exact mul_le_mul_of_nonneg_left (ih _ _) (mul_nonneg hu (ha i))
    · exact mul_le_mul_of_nonneg_left (ih _ _) (ha i)
    · exact mul_le_mul_of_nonneg_left (ih _ _) (ha i)

theorem lineWtB_nonneg {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) {b : ℚ × ℚ × ℚ}
    (h1 : 0 ≤ b.1) (h2 : 0 ≤ b.2.1) (h3 : 0 ≤ b.2.2) :
    ∀ (l : List Bool) (i : ℕ) (s : St), 0 ≤ lineWtB u a b i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simpa [lineWtB]
  | cons c l ih =>
    intro i s
    cases c <;> cases s <;> simp only [lineWtB, reduceCtorEq, ↓reduceIte, le_refl, one_mul]
    · exact ih _ _
    · exact ih _ _
    · exact mul_nonneg (mul_nonneg hu (ha i)) (ih _ _)
    · exact mul_nonneg (ha i) (ih _ _)
    · exact mul_nonneg (ha i) (ih _ _)

theorem lineWtB_smul (u : ℚ) (a : ℕ → ℚ) (t : ℚ) (b : ℚ × ℚ × ℚ) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWtB u a (t * b.1, t * b.2.1, t * b.2.2) i s l = t * lineWtB u a b i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> rfl
  | cons c l ih =>
    intro i s
    cases c <;> cases s <;> simp only [lineWtB, reduceCtorEq, ↓reduceIte, ih, mul_zero] <;> ring

theorem lineWtB_congr (u : ℚ) (b : ℚ × ℚ × ℚ) {a a' : ℕ → ℚ} :
    ∀ (l : List Bool) (i : ℕ) (s : St), (∀ j, i ≤ j → j < i + l.length → a j = a' j) →
      lineWtB u a b i s l = lineWtB u a' b i s l := by
  intro l
  induction l with
  | nil => intro i s _; cases s <;> rfl
  | cons c l ih =>
    intro i s h
    have hi : a i = a' i := h i le_rfl (by simp)
    have h' : ∀ j, i + 1 ≤ j → j < i + 1 + l.length → a j = a' j := by
      intro j hj1 hj2
      exact h j (by omega) (by simp; omega)
    cases c <;> cases s <;> simp only [lineWtB, reduceCtorEq, ↓reduceIte, ih _ _ h', hi]

/-- Appending one occupied site of activity `a (i + l.length)`: the end weight becomes `(0, a, a)`. -/
theorem lineWt_append_true (u : ℚ) (a : ℕ → ℚ) :
    ∀ (l : List Bool) (i : ℕ) (s : St), lineWt u a i s (l ++ [true]) =
      lineWtB u a (0, a (i + l.length), a (i + l.length)) i s l := by
  intro l
  induction l with
  | nil => intro i s; cases s <;> simp [lineWt, lineWtB]
  | cons c l ih =>
    intro i s
    have e : i + (c :: l).length = i + 1 + l.length := by simp; omega
    cases c <;> cases s <;> simp only [List.cons_append, lineWt, lineWtB, reduceCtorEq, ↓reduceIte, ih, e]

/-- The exact cut-occupied term: `cycWt l true <= a m * lineWtB (u, 1, 1) 0 O2 l`. -/
theorem cycWt_true_le_B {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) {m : ℕ}
    (l : List Bool) (hl : l.length = m) :
    cycWt u a m l true ≤ a m * lineWtB u a (u, 1, 1) 0 St.O2 l := by
  have ha' : ∀ i, 0 ≤ Function.update a m 1 i := by
    intro i
    by_cases h : i = m
    · subst h; simp
    · simp [Function.update_of_ne h, ha i]
  change a m * _ ≤ a m * _
  refine mul_le_mul_of_nonneg_left ?_ (ha m)
  by_cases hlast : l.getLastD false = true
  · simp only [hlast, ↓reduceIte]
    rw [lineWt_append_true, zero_add, hl, Function.update_self]
    rw [lineWtB_congr u _ l 0 St.O2 (a := Function.update a m 1) (a' := a)
      (fun j _ hj => by rw [Function.update_of_ne]; omega)]
    have hw := lineWtB_mono hu ha (b := ((0 : ℚ), (1 : ℚ), (1 : ℚ))) (b' := (u, 1, 1)) hu le_rfl le_rfl l 0 St.O2
    have h0 : 0 ≤ lineWtB u a (0, 1, 1) 0 St.O2 l := lineWtB_nonneg hu ha le_rfl zero_le_one zero_le_one l 0 St.O2
    split_ifs
    · nlinarith
    · linarith
  · have hf : l.getLastD false = false := by simpa using hlast
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have h1 := lineWt_O1_le_O2 hu ha l 0
    have h2 : u * lineWt u a 0 St.O2 l = lineWtB u a (u, 0, u) 0 St.O2 l := by
      rw [← lineWtB_std, ← lineWtB_smul]; simp
    have h3 := lineWtB_mono hu ha (b := (u, (0 : ℚ), u)) (b' := (u, 1, 1)) le_rfl zero_le_one hu1 l 0 St.O2
    calc u * lineWt u a 0 St.O1 l ≤ u * lineWt u a 0 St.O2 l := mul_le_mul_of_nonneg_left h1 hu
      _ = _ := h2
      _ ≤ _ := h3

/-- The cut-occupied half, exact form: `a m * O2 (Z3b (u, 1, 1) m 0)`. -/
theorem Zcyc_true_le_B {u : ℚ} {a : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    ∑ g : Fin m → Bool, cycWt u a m (List.ofFn g) true ≤ a m * (Z3b u a (u, 1, 1) m 0).2.2 := by
  have h := Z3bst_eq_sum u a (u, 1, 1) m 0 St.O2
  simp only [Z3bst] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => cycWt_true_le_B hu hu1 ha (List.ofFn g) List.length_ofFn

#print axioms Z3b_std
#print axioms Z3bst_eq_sum
#print axioms lineWt_append_true
#print axioms Zcyc_true_le_B

/-! ### The certificate lemma, relative form, general end weight -/

theorem Pf_pos_rel {f : ℕ → ℚ} : ∀ m i, (∀ j, i ≤ j → j < i + m → 1 ≤ f j) → 0 < Pf f m i := by
  intro m
  induction m with
  | zero => intro i _; simp [Pf]
  | succ m ih =>
    intro i hf
    simp only [Pf]
    exact mul_pos (by linarith [hf i le_rfl (by omega)]) (ih (i + 1) fun j h1 h2 => hf j (by omega) (by omega))

/-- The certificate lemma for `Z3b`: the hypotheses are needed only at the sites of the line `i, .., i + m - 1`, the end
weight at `i + m`.  With `b = (1, 0, 1)` this is `Z3_le` without the conditions beyond the line; with `b = (u, 1, 1)` the
end condition reads `f (i + m) <= a (i + m) * th (i + m + 1)` where `a (i + m)` is the activity of the cut site. -/
theorem Z3b_le_rel {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) {b : ℚ × ℚ × ℚ}
    (hb0 : 0 ≤ b.1) (hb0' : 0 ≤ b.2.1) (hb0'' : 0 ≤ b.2.2) :
    ∀ m i, (∀ j, i ≤ j → j ≤ i + m → 1 ≤ f j) → (∀ j, i ≤ j → j ≤ i + m + 1 → 1 ≤ th j) →
      b.1 ≤ 1 → b.2.1 * f (i + m) ≤ a (i + m) * th (i + m + 1) → b.2.2 ≤ th (i + m) →
      (∀ j, i ≤ j → j < i + m → 1 + a j * th (j + 1) ≤ th j * f j) →
      (∀ j, i ≤ j → j < i + m → f (j + 1) + u * a j * a (j + 1) * th (j + 2) ≤ f j * f (j + 1)) →
      0 ≤ (Z3b u a b m i).1 ∧ 0 ≤ (Z3b u a b m i).2.1 ∧ 0 ≤ (Z3b u a b m i).2.2 ∧
      (Z3b u a b m i).1 ≤ Pf f m i ∧
      (Z3b u a b m i).2.1 * f i ≤ a i * th (i + 1) * Pf f m i ∧
      (Z3b u a b m i).2.2 ≤ th i * Pf f m i := by
  intro m
  induction m with
  | zero =>
    intro i hf hth hb1 hb2 hb3 _ _
    simp only [Z3b, Pf, mul_one]
    simp only [Nat.add_zero] at hb2 hb3
    exact ⟨hb0, hb0', hb0'', hb1, hb2, hb3⟩
  | succ m ih =>
    intro i hf hth hb1 hb2 hb3 hO hE
    have hf' : ∀ j, i ≤ j → j ≤ i + m → 1 ≤ f j := fun j h1 h2 => hf j h1 (by omega)
    have hfe : ∀ j, i + 1 ≤ j → j ≤ i + 1 + m → 1 ≤ f j := fun j h1 h2 => hf j (by omega) (by omega)
    have hthe : ∀ j, i + 1 ≤ j → j ≤ i + 1 + m + 1 → 1 ≤ th j := fun j h1 h2 => hth j (by omega) (by omega)
    have e : i + 1 + m = i + (m + 1) := by omega
    have hb2' : b.2.1 * f (i + 1 + m) ≤ a (i + 1 + m) * th (i + 1 + m + 1) := by rw [e]; exact hb2
    have hb3' : b.2.2 ≤ th (i + 1 + m) := by rw [e]; exact hb3
    have hOe : ∀ j, i + 1 ≤ j → j < i + 1 + m → 1 + a j * th (j + 1) ≤ th j * f j :=
      fun j h1 h2 => hO j (by omega) (by omega)
    have hEe : ∀ j, i + 1 ≤ j → j < i + 1 + m → f (j + 1) + u * a j * a (j + 1) * th (j + 2) ≤ f j * f (j + 1) :=
      fun j h1 h2 => hE j (by omega) (by omega)
    obtain ⟨hE0, hO10, hO20, hEb, hO1b, hO2b⟩ := ih (i + 1) hfe hthe hb1 hb2' hb3' hOe hEe
    have hP := Pf_pos_rel m (i + 1) fun j h1 h2 => hf' j (by omega) (by omega)
    have hfi : 0 < f i := by linarith [hf i le_rfl (by omega)]
    have hfi1 : 0 < f (i + 1) := by linarith [hf (i + 1) (by omega) (by omega)]
    have hOi := hO i le_rfl (by omega)
    have hEi := hE i le_rfl (by omega)
    have hai := ha i
    have hua : 0 ≤ u * a i := mul_nonneg hu hai
    simp only [Z3b, Pf]
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · have h1 : u * a i * ((Z3b u a b m (i + 1)).2.1 * f (i + 1)) ≤
          u * a i * (a (i + 1) * th (i + 2) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO1b hua
      have h2 : f (i + 1) * (Z3b u a b m (i + 1)).1 ≤ f (i + 1) * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_left hEb hfi1.le
      have h3 : (f (i + 1) + u * a i * a (i + 1) * th (i + 2)) * Pf f m (i + 1) ≤
          f i * f (i + 1) * Pf f m (i + 1) := mul_le_mul_of_nonneg_right hEi hP.le
      have h4 : f (i + 1) * ((Z3b u a b m (i + 1)).1 + u * a i * (Z3b u a b m (i + 1)).2.1) ≤
          f (i + 1) * (f i * Pf f m (i + 1)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hfi1
    · have h1 : a i * (Z3b u a b m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      nlinarith
    · have h1 : a i * (Z3b u a b m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      have h2 : (1 + a i * th (i + 1)) * Pf f m (i + 1) ≤ th i * f i * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_right hOi hP.le
      nlinarith

/-- The relative form of `Z3_le`: no condition is needed beyond the line. -/
theorem Z3_le_rel {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (m i : ℕ)
    (hf : ∀ j, i ≤ j → j ≤ i + m → 1 ≤ f j) (hth : ∀ j, i ≤ j → j ≤ i + m + 1 → 1 ≤ th j)
    (hO : ∀ j, i ≤ j → j < i + m → 1 + a j * th (j + 1) ≤ th j * f j)
    (hE : ∀ j, i ≤ j → j < i + m → f (j + 1) + u * a j * a (j + 1) * th (j + 2) ≤ f j * f (j + 1)) :
    (Z3 u a m i).1 ≤ Pf f m i ∧ (Z3 u a m i).2.2 ≤ th i * Pf f m i := by
  have h := Z3b_le_rel hu ha (b := ((1 : ℚ), (0 : ℚ), (1 : ℚ))) zero_le_one le_rfl zero_le_one m i hf hth le_rfl
    (by simp only [zero_mul]; exact mul_nonneg (ha _) (le_trans zero_le_one (hth _ (by omega) (by omega))))
    (hth _ (by omega) (by omega)) hO hE
  rw [Z3b_std] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.2⟩

/-- The cut-occupied certificate: with the end weight `(u, 1, 1)` and `f (i + m) <= a (i + m) * th (i + m + 1)`. -/
theorem Z3b_cut_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (ha : ∀ i, 0 ≤ a i) (m i : ℕ)
    (hf : ∀ j, i ≤ j → j ≤ i + m → 1 ≤ f j) (hth : ∀ j, i ≤ j → j ≤ i + m + 1 → 1 ≤ th j)
    (hend : f (i + m) ≤ a (i + m) * th (i + m + 1))
    (hO : ∀ j, i ≤ j → j < i + m → 1 + a j * th (j + 1) ≤ th j * f j)
    (hE : ∀ j, i ≤ j → j < i + m → f (j + 1) + u * a j * a (j + 1) * th (j + 2) ≤ f j * f (j + 1)) :
    (Z3b u a (u, 1, 1) m i).2.2 ≤ th i * Pf f m i := by
  have h := Z3b_le_rel hu ha (b := (u, (1 : ℚ), (1 : ℚ))) hu zero_le_one zero_le_one m i hf hth hu1
    (by simpa using hend) (hth _ (by omega) (by omega)) hO hE
  exact h.2.2.2.2.2

#print axioms Z3b_le_rel
#print axioms Z3_le_rel
#print axioms Z3b_cut_le

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
