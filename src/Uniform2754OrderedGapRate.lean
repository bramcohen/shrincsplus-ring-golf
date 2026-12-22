import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def loadRate (g : Fin n → Status) (u b : ℕ) (j : Fin n) :=
  (sideRate (g j) u b (some false) + sideRate (g j) u b (some true))*16

theorem rate_nn (j : Fin n) : 0 ≤ loadRate g u b j :=
  mul_nonneg (add_nonneg (rateNonneg ..) (rateNonneg ..)) (by norm_num)

private theorem label_rate (hu : Width u) (hb : b<11) (h : Limit4 b g) (j : Fin n) :
    loadRate g u b j ≤ 2/128 + (if j∈raised b g then 6/128 else 0) := by
  have t (d : Bool) :
      sideRate (g j) u b (some d) ≤ Paired.gate u b d (ageAt b (g j)) (badge (g j)) := by
    have z := h.1.1 j
    have y := (legalAge z).1
    rw [sideRate]
    split
    · rename_i q
      rw [y.mpr q];norm_num [Paired.gate,enter]
    rename_i q
    simpa only [Paired.gate,tariff,if_neg (mt y.mp q)] using tariffRate hu hb z (if d then 2 else 0)
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (t false) (t true))
    (by norm_num : (0:ℚ)≤16)) ?_
  have tag := (legalAge (h.1.1 j)).2
  have ne := h.2 j
  have m := mem_range.mp (ageBound j g b)
  simp only [raised,mem_union,Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.star,ageCohort,mem_filter,mem_univ,true_and]
  have z := flatTop hu hb
  generalize ageAt b (g j)=a at *
  generalize badge (g j)=d at *
  have u : d=1 ∨ d=4 := by omega
  rcases u with rfl|rfl <;> interval_cases a <;> norm_num [Paired.gate,enter] <;> linarith

theorem rate_sum (hu : Width u) (hb : b < 11) (h : Limit4 b g) :
    (∑ j, loadRate g u b j) ≤ (2*(n:ℚ)+12)/128 := by
  refine le_trans (sum_le_sum (fun j _ => label_rate hu hb h j)) ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,←sum_filter,sum_const]
  have c : (univ.filter fun j => j ∈ raised b g).card ≤ 2 := by
    refine le_trans (card_le_card (fun j hj => (mem_filter.mp hj).2)) ?_
    exact le_trans (card_union_le ..) (add_le_add (oneStar h.1 2 (by decide)) (oneStar h.1 3 (by decide)))
  have e : ((univ.filter fun j => j ∈ raised b g).card : ℚ) ≤ 2 := by exact_mod_cast c
  simp only [nsmul_eq_mul]
  linarith

#print axioms rate_sum
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
