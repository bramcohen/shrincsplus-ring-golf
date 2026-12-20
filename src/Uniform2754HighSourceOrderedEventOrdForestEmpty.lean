import Uniform2754HighSourceOrderedEventOrdForestTable
import Uniform2754HighSourceOrderedEventOrdNorm2

/-! Uniform empty-label comparison. H is the forest horizon and N the
possibly shorter physical horizon. The last forest date has no roots. -/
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


theorem child_one (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (t : ℕ) (x : Site) : 1 ≤ K t x := by
  have hp : 0 ≤ (pp q r F t : ℝ) := by exact_mod_cast hr.hpp t
  calc
    (1:ℝ) = ∏ _c ∈ kids {x}, (1:ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one)
      (fun c _ => le_add_of_nonneg_right (mul_nonneg hp (table_nonneg hr ha hb H (t+1) c)))

theorem empty_le (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (end0 : roots H = ∅) (P : Finset Pin) (m t : ℕ) (ht : t + m ≤ H) (x : Site) :
    (Srec2 q r F roots a b P m ∅ t x : ℝ) ≤ S t x := by
  have hit (t : ℕ) (h : t ≤ H) (y : Site) (hy : y ∈ roots t) :
      ((1+a t:ℚ):ℝ) ≤ S t y := by
    have hlt : t < H := by
      by_contra! hn
      rw [le_antisymm h hn,end0] at hy
      exact notMem_empty _ hy
    rw [table_step hlt,entry,if_pos hy,Rat.cast_add,Rat.cast_one]
    exact le_mul_of_one_le_right (add_nonneg zero_le_one (by exact_mod_cast ha t))
      (child_one hr ha hb t y)
  induction m generalizing t x with
  | zero =>
    simp only [Srec2,if_true]
    split
    · exact hit t ht x ‹_›
    · rw [Rat.cast_zero]; exact table_nonneg hr ha hb H t x
  | succ m ih =>
    have hK : ((∏ c ∈ kids {x}, (1 + pp q r F t * Srec2 q r F roots a b P m ∅ (t+1) c) : ℚ) : ℝ)
        ≤ K t x := by
      rw [Rat.cast_prod]
      refine prod_le_prod ?_ fun c _ => ?_
      · intro c _
        have h0 := add_nonneg zero_le_one (mul_nonneg (hr.hpp t)
          (Srec2_nonneg hr roots ha hb P m ∅ (t+1) c))
        exact_mod_cast h0
      · rw [Rat.cast_add,Rat.cast_one,Rat.cast_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (t+1) (by omega) c)
          (by exact_mod_cast hr.hpp t)) _
    simp only [Srec2, notMem_empty, if_false, if_true]
    by_cases hx : x ∈ roots t
    · rw [if_pos hx]; exact hit t (by omega) x hx
    rw [if_neg hx]
    split
    · rw [Rat.cast_zero]; exact table_nonneg hr ha hb H t x
    rw [table_step (by omega : t < H),entry,if_neg hx]
    by_cases he : rootPartner (roots t) x
    · rw [if_pos he,if_pos he,sum_splits_empty rfl (splits_const_empty x),
        kidFac2_of_empty _ _ _ _ _ (fun _ => rfl),Rat.cast_mul,Rat.cast_add,Rat.cast_one]
      exact mul_le_mul_of_nonneg_left hK (add_nonneg zero_le_one (by exact_mod_cast hb t))
    · rw [if_neg he,if_neg he,Rat.cast_sub,Rat.cast_one]
      exact sub_le_sub hK le_rfl

#print axioms empty_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestJoint
