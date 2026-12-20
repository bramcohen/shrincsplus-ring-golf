import Uniform2754HighSourceOrderedEventOrdForestLabel

/-! Joint costs on the forest. A label A selects all the branches needed
by its pins together. No independence assumption is made between pins. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {q : ℚ} {r F a b : ℕ → ℚ} {roots : ℕ → Finset Site} {P : Finset Pin}
  {H N : ℕ}
local notation "S" => table q r F roots a b H
local notation "K" => childProd q r F S
local notation "e" => bearing q r F roots b S

variable {E : Field} {L : Label}

theorem children_nonneg (he : ∀ t x, 0 ≤ E t x) (hl : ∀ t x A, 0 ≤ L t x A)
    (roots : ℕ → Finset Site) (P : Finset Pin) (t : ℕ) (x : Site) (g : Site → Finset Pin) :
    0 ≤ children roots P E L t x g := by
  refine prod_nonneg fun c _ => ?_
  unfold leg
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact mul_nonneg (he _ _) (hl _ _ _)

def label (roots : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin) (E : Field) : ℕ → Label
  | 0 => fun _ _ _ => 0
  | m+1 => fun t x A =>
      if A = ∅ ∨ x ∈ roots t ∨ ((t,x) ∈ P ∧ (t,x) ∉ A) then 0
      else bond b P t x A *
        cost roots P E (label roots b P E m) t x (A.erase (t,x))

def labels (roots : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin)
    (E : Field) (N : ℕ) : Label := fun t => label roots b P E (N-t) t

theorem label_nonneg (hb : ∀ t, 0 ≤ b t) (he : ∀ t x, 0 ≤ E t x)
    (m t : ℕ) (x : Site) (A : Finset Pin) : 0 ≤ label roots b P E m t x A := by
  induction m generalizing t x A with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [label]
    split
    · exact le_rfl
    · exact mul_nonneg (bond_nonneg hb _ _ _ _)
        (sum_nonneg fun g _ => children_nonneg he ih roots P t x g)

theorem labels_local (hb : ∀ t, 0 ≤ b t) (he : ∀ t x, 0 ≤ E t x) :
    Local roots b P E (labels roots b P E N) N := by
  constructor
  · exact fun t x A => label_nonneg hb he _ _ x A
  intro t ht x hx A hA hp
  have hn : ¬ (A = ∅ ∨ x ∈ roots t ∨ ((t,x) ∈ P ∧ (t,x) ∉ A)) := by tauto
  unfold labels
  rw [show N-t = N-(t+1)+1 by omega,label]
  simp only [if_neg hn]
  exact le_rfl

def release (roots : ℕ → Finset Site) (P : Finset Pin) (E : Field)
    (L : Label) (t : ℕ) (A : Finset Pin) : ℝ :=
  ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (SplitsR (roots t) A),
    ∏ x ∈ roots t, children roots P E L t x g

def budget (roots : ℕ → Finset Site) (P : Finset Pin) (E : Field) (L : Label) :
    ℕ → ℕ → Finset Pin → ℝ
  | 0, _, B => if B = ∅ then 1 else 0
  | n+1, t, B => ∑ A ∈ B.powerset,
      release roots P E L t A * budget roots P E L n (t+1) (B \ A)

theorem budget_nonneg (he : ∀ t x, 0 ≤ E t x) (hl : ∀ t x A, 0 ≤ L t x A)
    (n t : ℕ) (B : Finset Pin) : 0 ≤ budget roots P E L n t B := by
  induction n generalizing t B with
  | zero => rw [budget]; split <;> norm_num
  | succ n ih =>
    rw [budget]
    exact sum_nonneg fun A _ => mul_nonneg (sum_nonneg fun g _ =>
      prod_nonneg fun x _ => children_nonneg he hl roots P t x g) (ih _ _)

#print axioms labels_local
#print axioms budget_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
