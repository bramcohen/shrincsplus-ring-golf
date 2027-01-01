import ReaderMeasureSpace2752

/-! Clear a single denominator across all positions. ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable (d : Draw)

def denominator : ℕ := ∏ b, (d.wt b).den

def count (b : d.I) : ℕ :=
  (d.wt b).num.toNat * ∏ x ∈ univ.erase b, (d.wt x).den

abbrev Population := Σ b, Fin (count d b)

theorem denominator_pos : 0 < denominator d :=
  prod_pos (fun b _ => (d.wt b).den_pos)

theorem count_cast (b : d.I) : (count d b : ℚ) = denominator d * d.wt b := by
  have h : ((d.wt b).num.toNat : ℚ) = ((d.wt b).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (d.pos b).le)
  unfold count denominator
  rw [← mul_prod_erase univ (fun x => (d.wt x).den) (mem_univ b),
    Nat.cast_mul,Nat.cast_mul,h,← Rat.mul_den_eq_num]
  ac_rfl

theorem integral (g : d.I → ℚ) :
    (∑ x : Population d, g x.1) = denominator d * ∑ b, d.wt b * g b := by
  rw [Fintype.sum_sigma,mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,count_cast,mul_assoc]

theorem population_card : Fintype.card (Population d) = denominator d := by
  have h := integral d (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,d.total] at h
  exact_mod_cast h

theorem count_event (P : d.I → Prop) :
    (Fintype.card {x : Population d // P x.1} : ℚ) =
      denominator d * ∑ b, if P b then d.wt b else 0 := by
  have h := integral d (fun b => if P b then 1 else 0)
  simpa only [Fintype.card_subtype,sum_boole,mul_ite,mul_one,mul_zero] using h

#print axioms denominator_pos
#print axioms count_cast
#print axioms integral
#print axioms population_card
#print axioms count_event
end
end Uniform2752.Reader.Prep.Measure
