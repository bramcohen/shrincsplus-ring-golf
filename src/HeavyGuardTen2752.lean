import Uniform2752InteriorBandTripleCaps

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
variable {S : Finset Arc} {r : ℤ}

theorem double_hit {x : Arc} (hit : Hit 10 r x) : Hit 11 (2*r) x := by
  obtain ⟨_,z,hz,lt,eq⟩ := hit
  have sh : 11-2-x.1.val = (10-2-x.1.val)+1 := by omega
  refine ⟨by omega,2*z,?_,?_,?_⟩
  · unfold left at hz ⊢
    rw [sh,size_succ,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz (by decide)
  · unfold right at lt ⊢
    rw [sh,size_succ,mul_left_comm]
    exact mul_lt_mul_of_pos_left lt (by decide)
  · unfold same at eq ⊢
    rw [Int.mul_emod,eq,← Int.mul_emod]

theorem guard_ten_point : ∀ x ∈ donors,
    raw 10 x * base x * 1 ≤ (if 2 ≤ x.1.val then 15 else 7) * divisor x := by
  decide +kernel

theorem guard_ten (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, price 10 x ≤ 22 := by
  have point (x : Arc) (hx : x ∈ S) : price 10 x ≤ 7 + (if 2 ≤ x.1.val then 8 else 0) := by
    have e := price_le (by decide : 0 < 1) (guard_ten_point x (sub hx))
    split_ifs at e ⊢ <;> norm_num at e ⊢ <;> linarith
  have liftAll (x : Arc) (hx : x ∈ S) := double_hit (hit x hx)
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have a : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two h sub liftAll
  have b : ((S.filter fun x => 2 ≤ x.1.val).card : ℚ) ≤ 1 := by
    exact_mod_cast one_old h sub liftAll
  linarith

theorem guard_ten_triple (h : Minimal S) (sub : S ⊆ early) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, (raw 10 x : ℚ) ≤ 10 := by
  have point (x : Arc) (hx : x ∈ S) :
      (raw 10 x : ℚ) ≤ 3 + (if x.1.val = 1 then 4 else 0) := by
    have := early_age x (sub hx)
    interval_cases a : x.1.val <;> norm_num [raw,a]
  have liftAll (x : Arc) (hx : x ∈ S) := double_hit (hit x hx)
  have one : (S.filter fun x => x.1.val = 1).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨sx,a⟩ := mem_filter.mp hx
    obtain ⟨sy,b⟩ := mem_filter.mp hy
    by_contra ne
    exact conflict (liftAll x sx) (liftAll y sy)
      (no_pair x (sub sx) y (sub sy) (Fin.ext (a.trans b.symm)) ne)
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have a : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two h (sub.trans early_sub) liftAll
  have b : ((S.filter fun x => x.1.val = 1).card : ℚ) ≤ 1 := by exact_mod_cast one
  linarith

#print axioms double_hit
#print axioms guard_ten_point
#print axioms guard_ten
#print axioms guard_ten_triple
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
