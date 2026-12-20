import Uniform2754CarrierThirdMoment

/-! The two reuse counts together cannot exceed the noncenter load. -/
namespace Uniform2754.CarrierThird
open Polynomial Finset
noncomputable section

def Bounded (P : BiQ) (n : ℕ) := ∀ x t, n < x+t → (P.coeff x).coeff t = 0

theorem Bounded.add {P Q : BiQ} {n : ℕ} (hp : Bounded P n) (hq : Bounded Q n) :
    Bounded (P+Q) n := by
  intro x t h
  rw [coeff_add,coeff_add,hp x t h,hq x t h,zero_add]

theorem Bounded.mul {P Q : BiQ} {n m : ℕ} (hp : Bounded P n) (hq : Bounded Q m) :
    Bounded (P*Q) (n+m) := by
  intro x t h
  rw [coeff_mul,finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_mul]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_antidiagonal] at hi hj
  by_cases lt : n < i.1+j.1
  · rw [hp _ _ lt,zero_mul]
  · rw [hq i.2 j.2 (by omega),mul_zero]

theorem scalar_bound (q : ℚ) (n : ℕ) : Bounded (scalar q) n := by
  intro x t h
  rw [scalar,RingHom.comp_apply,coeff_C]
  split
  · rw [coeff_C,if_neg (by omega)]
  · simp

theorem Bounded.pow {P : BiQ} (hp : Bounded P 1) (n : ℕ) : Bounded (P^n) n := by
  induction n with
  | zero => simpa using scalar_bound 1 0
  | succ n ih => rw [pow_succ]; exact ih.mul hp

theorem moments_bound (a b c d : ℕ) :
    Bounded (A^a * B^b * (D+2*S)^c * D^d) (a+b+c+d) := by
  have outer : Bounded X 1 := by
    intro x t h
    rw [coeff_X]
    split
    · rw [coeff_one,if_neg (by omega)]
    · simp
  have inner : Bounded (C X) 1 := by
    intro x t h
    rw [coeff_C]
    split
    · rw [coeff_X,if_neg (by omega)]
    · simp
  have one : Bounded 1 1 := by simpa using scalar_bound 1 1
  have two : Bounded 2 0 := by simpa only [map_ofNat] using scalar_bound 2 0
  have three : Bounded 3 1 := by simpa only [map_ofNat] using scalar_bound 3 1
  have hA : Bounded A 1 := one.add outer
  have hB : Bounded B 1 := (one.add inner).add outer
  have third := scalar_bound (1/3) 0
  have hS : Bounded S 1 := third.mul inner
  have hD : Bounded D 1 := third.mul ((three.add inner).add outer)
  exact (((hA.pow a).mul (hB.pow b)).mul ((hD.add (two.mul hS)).pow c)).mul (hD.pow d)

#print axioms moments_bound
end
end Uniform2754.CarrierThird
