import Uniform2754CarrierPackedRoll

/-! Propagate moment bounds through the last two rolls. Only the checked
rectangle matters, since multiplication by a nonnegative polynomial
cannot lower a degree. The final fee can depend on the reuse count. -/
namespace Uniform2754.CarrierPacked
open Polynomial Finset
noncomputable section

def below (H n : ℕ) (P Q : Bi) : Prop :=
  ∀ t ≤ H, ∀ j < n, (P.coeff t).coeff j ≤ (Q.coeff t).coeff j

theorem below_of_check {H n b : ℕ} {P Q : Bi}
    (hp : atXY P 1 1 < base b) (hq : atXY Q 1 1 < base b)
    (op : atXY P 1 (base b) < base b^n) (oq : atXY Q 1 (base b) < base b^n)
    (ok : check b (n*(H+1)) (atXY P (base b^n) (base b))
      (atXY Q (base b^n) (base b)) = true) : below H n P Q := by
  intro t ht j hj
  apply cert hp hq op oq ok t j hj
  rw [Nat.mul_succ]
  have := Nat.mul_le_mul_left n ht
  omega

theorem roll_mono {H n : ℕ} {P Q : Bi} (bound : below H n P Q)
    (w : ℕ → Polynomial ℕ) (j : ℕ) (hj : j < n) :
    (roll H P w).coeff j ≤ (roll H Q w).coeff j := by
  simp only [roll,finsetSum_coeff,coeff_mul]
  refine sum_le_sum fun t ht => sum_le_sum fun pair hpair => ?_
  have he := Finset.mem_antidiagonal.mp hpair
  have he' : pair.1 + pair.2 = j := he
  exact Nat.mul_le_mul_right _ (bound t (by simpa using ht) pair.1 (by omega))

def fee (n : ℕ) (P : Polynomial ℕ) (w : ℕ → ℕ) :=
  ∑ t ∈ range n, P.coeff t * w t

theorem propagate {H n b L : ℕ} {P Q : Bi} (bound : below H n P Q)
    {w : ℕ → Polynomial ℕ} {R : Polynomial ℕ}
    (ok : validate b L H n (atXY Q) (atXY (reversed H w)) (fun x => R.eval x) = true)
    (v : ℕ → ℕ) : fee n (roll H P w) v ≤ fee n R v := by
  refine sum_le_sum fun j hj => Nat.mul_le_mul_right _ ?_
  exact (roll_mono bound w j (mem_range.mp hj)).trans (validate_sound ok j (mem_range.mp hj))

theorem scalar_roll (N : ℕ) (R : Polynomial ℕ) (v : ℕ → ℕ) :
    (roll N (R.map C) (fun t => C (v t))).coeff 0 = fee (N+1) R v := by
  simp only [roll,fee,finsetSum_coeff,coeff_map,← map_mul,coeff_C_zero]

theorem two_checks {H N b L b' L' : ℕ} {P Q : Bi} (bound : below H (N+1) P Q)
    {w : ℕ → Polynomial ℕ} {R : Polynomial ℕ}
    (first : validate b L H (N+1) (atXY Q) (atXY (reversed H w)) (fun x => R.eval x) = true)
    (v : ℕ → ℕ) (cap : ℕ)
    (last : validate b' L' N 1 (atXY (R.map C))
      (atXY (reversed N (fun t => C (v t)))) (fun x => (C cap).eval x) = true) :
    fee (N+1) (roll H P w) v ≤ cap := by
  refine (propagate bound first v).trans ?_
  have h := validate_sound (Q := C cap) last 0 (by decide)
  rwa [scalar_roll,coeff_C_zero] at h

#print axioms two_checks
end
end Uniform2754.CarrierPacked
