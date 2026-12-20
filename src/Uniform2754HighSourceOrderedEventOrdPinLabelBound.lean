import Uniform2754HighSourceOrderedEventOrdPinBoundOn

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

open ForestJoint ForestMass
variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P A : Finset Pin} {E : Field}
variable (ha : A ⊆ P) (he : ∀ s x, 0 ≤ E s x) (hb : ∀ t, 0 ≤ b t)
local notation "w" => (fun p : Pin => marked b P (Prod.fst p) (Prod.snd p))
local notation "nilB" => (fun _ : ℕ => (0:ℚ))

private theorem canon_sub {t : ℕ} {x c : Site} (h : A ⊆ P) (hx : (t,x) ∈ P → (t,x) ∈ A)
    (hc : canonLeg (R t) P t x c) : canonLeg (R t) A t x c := by
  rcases hc with hR|⟨hR,hc⟩
  · exact Or.inl hR
  exact Or.inr ⟨hR,fun y hy hp => ⟨hx (hc y hy (h hp)).1,(hc y hy (h hp)).2⟩⟩

def LabelBound (R : ℕ → Finset Site) (b : ℕ → ℚ) (P A : Finset Pin) (E : Field) (n : ℕ) :=
  ∀ t x U, U ⊆ A → label R b P E n t x U ≤
    (∏ p ∈ U, marked b P p.1 p.2) * label R nilB A E n t x U

include ha he hb
theorem arc_bound {n : ℕ} (ih : LabelBound R b P A E n) (t : ℕ) (x c : Site)
    (hx : x ∈ R t ∨ ((t,x) ∈ P → (t,x) ∈ A)) :
    BoundOn A w (arc R b P E n t x c) (arc R nilB A E n t x c) := by
  constructor
  · apply le_def.mpr
    intro U
    change 0 ≤ leg R P E (label R b P E n) t x c U
    unfold leg
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact mul_nonneg (he _ _) (label_nonneg hb he _ _ _ _)
  intro U hu
  by_cases h0 : U = ∅
  · subst U
    rw [arc_unit,arc_unit,prod_empty,one_mul]
  change leg R P E (label R b P E n) t x c U ≤
    (∏ p ∈ U, w p) * leg R A E (label R nilB A E n) t x c U
  simp only [leg,if_neg h0]
  have hnn : 0 ≤ ∏ p ∈ U, w p := prod_nonneg fun _ _ => marked_nonneg hb
  split
  · split
    · simp
    · exact mul_nonneg hnn (mul_nonneg (he _ _) (label_nonneg (fun _ => le_rfl) he _ _ _ _))
  · rename_i hc
    have hca : ¬ ((t+1,c) ∈ U ∧ ¬ canonLeg (R t) A t x c) := by
      rintro ⟨hm,hn⟩
      apply hn
      rcases hx with hr|hx
      · exact Or.inl hr
      exact canon_sub ha hx (of_not_not (fun hh => hc ⟨hm,hh⟩))
    rw [if_neg hca,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih _ _ U hu) (he _ _)

theorem label_bound (R : ℕ → Finset Site) (n : ℕ) : LabelBound R b P A E n := by
  induction n with
  | zero => intro t x U _; simp [label]
  | succ n ih =>
    intro t x U hu
    simp only [label]
    split
    · have hnn : 0 ≤ ∏ p ∈ U, w p := prod_nonneg fun _ _ => marked_nonneg hb
      apply mul_nonneg hnn
      exact label_nonneg (fun _ => le_rfl) he (n+1) t x U
    rename_i hv
    have hx : (t,x) ∈ P → (t,x) ∈ U := by tauto
    have h0 : ¬ (U = ∅ ∨ x ∈ R t ∨ ((t,x) ∈ A ∧ (t,x) ∉ U)) :=
      fun k => hv (k.imp_right (fun q => q.imp_right (fun a => ⟨ha a.1,a.2⟩)))
    have hh (c : Site) := arc_bound ha he hb ih t x c (Or.inr (fun z => hu (hx z)))
    have hc := ((hh (step x false)).mul (hh (step x true))).2 (U.erase (t,x)) ((erase_subset _ _).trans hu)
    change (branch R P E (label R b P E n) t x).coeff _ ≤
      _ * (branch R A E (label R nilB A E n) t x).coeff _ at hc
    rw [branch_coeff,branch_coeff] at hc
    rw [if_neg h0,show bond nilB A t x U = 1 by simp [bond],one_mul]
    refine (mul_le_mul_of_nonneg_left hc (bond_nonneg hb _ _ _ _)).trans_eq ?_
    rw [← mul_assoc]
    refine congrArg (· * _) ?_
    by_cases hm : (t,x) ∈ U
    · rw [bond,if_pos hm]
      exact mul_prod_erase _ w hm
    · rw [bond,if_neg hm,one_mul,erase_eq_of_notMem hm]

#print axioms label_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
