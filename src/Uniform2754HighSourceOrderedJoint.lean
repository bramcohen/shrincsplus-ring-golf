import Uniform2754HighSourceOrderedExp
/-!
The joint law of resolution vector and end status, true against model (amine-s1), step P4.  DRAFT, UNTESTED (not built).  No `sorry`.

* `RE` : a helper's outcome (resolution vector `r`, end status `e`), with the order `(r, e) ≤ (r', e')` iff `r ≤ r'` and `e = e'` (end status DISCRETE: the future value depends on `e` and is arbitrary).
* `joint_dom` : for every up-set `U` of `RE` the true mass `∑_{x ∈ U} P_true(x)` is at most the model mass: `Dominates (trueJ) (modelJ)`.  The mass of an up-set is the expectation of its indicator, a
  nonnegative function monotone in the prefix, so `trueExp_le` applies; linearity of `ET` and `vrec` in `g` turns the sum over the up-set into that indicator.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

structure RE where
  r : Res
  e : St
deriving DecidableEq

instance : Fintype RE :=
  Fintype.ofEquiv (Res × St) ⟨fun p => ⟨p.1, p.2⟩, fun a => (a.r, a.e), fun _ => rfl, fun _ => rfl⟩

instance : Preorder RE where
  le a b := a.r ≤ b.r ∧ a.e = b.e
  le_refl a := ⟨le_rfl, rfl⟩
  le_trans a b c h1 h2 := ⟨le_trans h1.1 h2.1, h1.2.trans h2.2⟩

/-- Indicator of one outcome. -/
def ptInd (x : RE) (p : Res) (s : St) : ℚ := if (⟨p, s⟩ : RE) = x then 1 else 0

/-- Indicator of a set of outcomes. -/
def upInd (U : Finset RE) (p : Res) (s : St) : ℚ := if (⟨p, s⟩ : RE) ∈ U then 1 else 0

theorem sum_ptInd (U : Finset RE) (p : Res) (s : St) : ∑ x ∈ U, ptInd x p s = upInd U p s := by
  unfold ptInd upInd
  simp [Finset.sum_ite_eq]

theorem ET_sum {H : Type} [Fintype H] (T : ℕ → H → H → ℚ) {ι : Type} (U : Finset ι) (f : ι → H → ℚ) :
    ∀ n h, ET T (fun h => ∑ x ∈ U, f x h) n h = ∑ x ∈ U, ET T (f x) n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [ET]
    simp_rw [ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem vrec_sum (R : Rows) (pat : Pat) {ι : Type} (U : Finset ι) (f : ι → Res → St → ℚ) :
    ∀ k d s p, vrec R pat (fun p s => ∑ x ∈ U, f x p s) k d s p = ∑ x ∈ U, vrec R pat (f x) k d s p := by
  intro k
  induction k with
  | zero => intro d s p; rfl
  | succ k ih =>
    intro d s p
    simp only [vrec]
    simp_rw [ih, Finset.mul_sum]
    exact Finset.sum_comm

theorem upInd_nonneg (U : Finset RE) (p : Res) (s : St) : 0 ≤ upInd U p s := by
  unfold upInd; split_ifs <;> norm_num

theorem upInd_mono {U : Finset RE} (hU : ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U) :
    ∀ s p p', p ≤ p' → upInd U p s ≤ upInd U p' s := by
  intro s p p' hpp
  unfold upInd
  by_cases hp : (⟨p, s⟩ : RE) ∈ U
  · have hp' : (⟨p', s⟩ : RE) ∈ U := hU _ hp _ ⟨hpp, rfl⟩
    rw [if_pos hp, if_pos hp']
  · rw [if_neg hp]
    split_ifs <;> norm_num

/-- The true joint law of (resolution vector, end status) of a helper started at history `h0`. -/
def trueJ {H : Type} [Fintype H] (st : TrueStep H) (h0 : H) (x : RE) : ℚ :=
  ET (trueT st) (fun h => ptInd x (st.pre h) (st.stat h)) 4 h0

/-- The model joint law, from status `s` and prefix `p` at day 0. -/
def modelJ (R : Rows) (pat : Pat) (s : St) (p : Res) (x : RE) : ℚ :=
  vrec R pat (ptInd x) 4 0 s p

/-- **Joint domination.**  The true joint law of (resolution vector, end status) is dominated by the model's, with the discrete order on the end status. -/
theorem joint_dom {H : Type} [Fintype H] (st : TrueStep H) {R : Rows} (hR : R.Good) {pat : Pat}
    (hb : TrueStepBounds st R pat) (h0 : H) :
    Dominates (trueJ st h0) (modelJ R pat (st.stat h0) (st.pre h0)) := by
  intro U hU
  have hg0 : ∀ p s, 0 ≤ upInd U p s := fun p s => upInd_nonneg U p s
  have key := trueExp_le st hR hb (upInd U) hg0 (upInd_mono hU) h0
  have e1 : ∑ x ∈ U, trueJ st h0 x = ET (trueT st) (fun h => upInd U (st.pre h) (st.stat h)) 4 h0 := by
    unfold trueJ
    rw [← ET_sum (trueT st) U (fun x h => ptInd x (st.pre h) (st.stat h))]
    simp_rw [sum_ptInd]
  have e2 : ∑ x ∈ U, modelJ R pat (st.stat h0) (st.pre h0) x =
      vrec R pat (upInd U) 4 0 (st.stat h0) (st.pre h0) := by
    unfold modelJ
    rw [← vrec_sum R pat U (fun x p s => ptInd x p s)]
    simp_rw [sum_ptInd]
  rw [e1, e2]
  exact key

#print axioms joint_dom
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
