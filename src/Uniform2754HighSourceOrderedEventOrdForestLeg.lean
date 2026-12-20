import Uniform2754HighSourceOrderedEventOrdForestEmpty

/-! Normalize a whole child label at once. The incoming bearing cost
occurs only once even if several pins travel together on that leg. -/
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

abbrev Label := ℕ → Site → Finset Pin → ℝ

def leg (roots : ℕ → Finset Site) (P : Finset Pin) (E : Field) (L : Label)
    (t : ℕ) (x c : Site) (A : Finset Pin) : ℝ :=
  if A = ∅ then 1
  else if (t+1,c) ∈ A ∧ ¬ canonLeg (roots t) P t x c then 0
  else E t c * L (t+1) c A

def children (roots : ℕ → Finset Site) (P : Finset Pin) (E : Field) (L : Label)
    (t : ℕ) (x : Site) (g : Site → Finset Pin) : ℝ :=
  ∏ c ∈ kids {x}, leg roots P E L t x c (g c)

def cost (roots : ℕ → Finset Site) (P : Finset Pin) (E : Field) (L : Label)
    (t : ℕ) (x : Site) (A : Finset Pin) : ℝ :=
  ∑ g ∈ (Fintype.piFinset fun _ : Site => A.powerset).filter (Splits x A),
    children roots P E L t x g

def bond (b : ℕ → ℚ) (P : Finset Pin) (t : ℕ) (x : Site) (A : Finset Pin) : ℝ :=
  if (t,x) ∈ A then ((1 + b t : ℚ) ^ (if (t,sh x) ∈ P then 1 else 0) : ℚ) else 1

structure Local (roots : ℕ → Finset Site) (b : ℕ → ℚ) (P : Finset Pin)
    (E : Field) (L : Label) (N : ℕ) : Prop where
  nonneg : ∀ t x A, 0 ≤ L t x A
  step : ∀ t < N, ∀ x ∉ roots t, ∀ A : Finset Pin, A ≠ ∅ →
    ((t,x) ∈ P → (t,x) ∈ A) →
    bond b P t x A * cost roots P E L t x (A.erase (t,x)) ≤ L t x A

variable {L : Label}
local notation "β" => (fun (s : ℕ) (y : Site) => (bumpS (b s) (roots s) y : ℝ))

theorem children_le (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (P : Finset Pin) {m t : ℕ} (ht : t+1+m ≤ H)
    (ih : ∀ c A, A ≠ ∅ →
      (Srec2 q r F roots a b P m A (t+1) c : ℝ) ≤ β (t+1) c * K (t+1) c * L (t+1) c A)
    (x : Site) (g : Site → Finset Pin) :
    (kidFac2 q r F (roots t) P (fun A s y => Srec2 q r F roots a b P m A s y) t x g : ℝ)
      ≤ K t x * children roots P e L t x g := by
  have hp : 0 ≤ (pp q r F t : ℝ) := by exact_mod_cast hr.hpp t
  unfold kidFac2 children childProd
  rw [Rat.cast_prod,← prod_mul_distrib]
  refine prod_le_prod ?_ ?_
  · intro c _
    apply Rat.cast_nonneg.mpr
    split_ifs
    · exact add_nonneg zero_le_one (mul_nonneg (hr.hpp _) (Srec2_nonneg hr roots ha hb P _ _ _ _))
    · exact le_rfl
    · exact mul_nonneg (hr.hpp _) (Srec2_nonneg hr roots ha hb P _ _ _ _)
  intro c _
  unfold leg
  by_cases hg : g c = ∅
  · rw [if_pos hg,if_pos hg,mul_one,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (empty_le hr ha hb end0 P _ _ ht c) hp) _
  rw [if_neg hg,if_neg hg]
  split
  · simp
  rw [Rat.cast_mul,bearing]
  split
  · rename_i hc
    have hz : Srec2 q r F roots a b P m (g c) (t+1) c = 0 := by
      cases m <;> simp [Srec2,hg,hc]
    simp [hz]
  have hd : 0 < 1 + (pp q r F t : ℝ) * S (t+1) c :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (table_nonneg hr ha hb H (t+1) c))
  refine (mul_le_mul_of_nonneg_left (ih c _ hg) hp).trans_eq ?_
  rw [← mul_assoc (1 + _), mul_div_cancel₀ _ hd.ne']
  ring

#print axioms children_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
