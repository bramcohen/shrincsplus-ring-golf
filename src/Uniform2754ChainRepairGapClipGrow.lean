import Uniform2754ChainRepairGapLoadWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def swell (n : ℕ) := (65/64:ℚ)^n*(67/64)^2

def raised (b : ℕ) (g : Fin n → Status) := star b g 2 ∪ star b g 3

theorem flatTop (hu : Width u) (hb : b<11) : startRate u b ≤ 1/2048 := by
  have f : ∀ x : Fin 11, startRate 16 x.val ≤ 1/2048 ∧
        startRate 32 x.val ≤ 1/2048 ∧ startRate 64 x.val ≤ 1/2048 := by decide +kernel
  rcases hu with rfl|rfl|rfl
  · exact (f ⟨b,hb⟩).1
  · exact (f ⟨b,hb⟩).2.1
  · exact (f ⟨b,hb⟩).2.2

theorem multiplier (hu : Width u) (hb : b<11) (h : Limit4 b g) (j : Fin n) :
    1 + sideRate (g j) u b (some false)*16 + sideRate (g j) u b (some true)*16 ≤
      65/64 * (if j∈raised b g then 67/64 else 1) := by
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
  refine le_trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (t false)
    (by norm_num : (0:ℚ)≤16)) _) (mul_le_mul_of_nonneg_right (t true) (by norm_num))) ?_
  have tag := (legalAge (h.1.1 j)).2
  have ne := h.2 j
  have m := mem_range.mp (ageBound j g b)
  simp only [raised,mem_union,Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.star,ageCohort,mem_filter,mem_univ,true_and]
  have z := flatTop hu hb
  generalize ageAt b (g j)=a at *
  generalize badge (g j)=d at *
  have u : d=1 ∨ d=4 := by omega
  rcases u with rfl|rfl <;> interval_cases a <;> norm_num [Paired.gate,enter] <;> linarith

theorem allPower (hu : Width u) (hb : b<11) (h : Limit4 b g) :
    (∑ p : Pick (Fin n),weight g u b p * 16^(load p false + load p true)) ≤ swell n := by
  have e := polynomial (RingHom.id ℚ) 16 16 g u b
  simp only [RingHom.id_apply,←pow_add] at e
  rw [e]
  refine le_trans (prod_le_prod ?_ (fun j _ => multiplier hu hb h j)) ?_
  · intro j _
    have a := rateNonneg (g j) u b (some false)
    have t := rateNonneg (g j) u b (some true)
    positivity
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←prod_filter,prod_const]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by norm_num)
  refine le_trans (card_le_card (fun j hj => (mem_filter.mp hj).2)) ?_
  exact le_trans (card_union_le ..) (add_le_add (oneStar h.1 2 (by decide)) (oneStar h.1 3 (by decide)))
#print axioms allPower
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
