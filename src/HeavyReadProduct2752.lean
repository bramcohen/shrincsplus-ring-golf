import HeavyReadCount2752

namespace Uniform2752.Heavy.Middle.Read
open Finset
set_option autoImplicit false
noncomputable section
variable {I : Type} [Fintype I] (a : I → Fin 5) (b w : I → Word)

def family : Finset (I → Word) :=
  Fintype.piFinset fun i => completions (a i) (b i) (w i)

def weight : ℚ := ∏ i, paddingWeight (a i) (b i) (w i)

theorem family_unit : (family a b w).card * weight a b w = 1 := by
  rw [family,Fintype.card_piFinset,Nat.cast_prod,weight,← prod_mul_distrib]
  simp only [completion_unit,prod_const_one]

theorem stops_fixed {v : I → Word} (hv : v ∈ family a b w) :
    (fun i => stop (a i) (b i) (w i)) = fun i => stop (a i) (b i) (v i) := by
  funext i
  exact stop_eq ((compatible _ _ _ _).mp (Fintype.mem_piFinset.mp hv i))

/-- The caller may compute all misses and all carries jointly from the
exit vector. In particular there is no independence premise on price. -/
theorem transport (price : (I → ℕ) → ℚ) :
    (∑ v ∈ family a b w, weight a b w * price (fun i => stop (a i) (b i) (v i))) =
      price (fun i => stop (a i) (b i) (w i)) := by
  calc
    _ = ∑ _v ∈ family a b w, weight a b w * price (fun i => stop (a i) (b i) (w i)) := by
      apply sum_congr rfl
      intro v hv
      rw [stops_fixed a b w hv]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,family_unit,one_mul]

theorem order_average (l : ℕ) (p : Equiv.Perm (Fin l) → ℚ) (x : ℚ)
    (h : ∀ e, p e = x) : (∑ e, p e / l.factorial) = x := by
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have pos : (0 : ℚ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  field_simp

#print axioms family_unit
#print axioms stops_fixed
#print axioms transport
#print axioms order_average
end
end Uniform2752.Heavy.Middle.Read
