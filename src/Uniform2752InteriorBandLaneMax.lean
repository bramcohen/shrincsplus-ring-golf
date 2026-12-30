import Uniform2752InteriorBandLanePair

/-! Parallel maxima at an arbitrary stride. See InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandLane
open Uniform2754.SideEval.Wide Finset Alias29.Radix
set_option autoImplicit false
set_option maxHeartbeats 1000000

def half (w n z : Nat) :=
  pair w (2^w * ones (w+1) n) (z % 2^(n*(w+1))) (z >>> (n*(w+1)))

def reduce (w d : Nat) : Nat → Nat → Nat
  | 0, z => z
  | k+1, z => reduce w d k (half w (d*2^k) z)

variable {w n d k i : Nat} {x : Nat → Nat}

theorem split_vec (w n : Nat) (x : Nat → Nat) :
    vec w (n+n) x = vec w n x + 2^(n*w)*vec w n (fun i => x (n+i)) := by
  unfold vec encode
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add,Nat.mul_comm n w,pow_mul]
  ring

theorem half_eq (hx : ∀ i < n+n, x i < 2^w) :
    half w n (vec (w+1) (n+n) x) =
      vec (w+1) n (fun i => max (x i) (x (n+i))) := by
  have low (i) (hi : i < n) := hx i (by omega)
  have small : vec (w+1) n x < 2^(n*(w+1)) :=
    vecBound (fun i hi => by have := low i hi; rw [pow_succ]; omega)
  rw [half,split_vec,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small,
    Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small,zero_add,onesEq _ _ (by omega),times]
  simp only [mul_one]
  exact pair_eq low (y := fun i => x (n+i)) (fun i hi => hx _ (by omega))

theorem reduce_le (hx : ∀ j < d*2^k, x j < 2^w) (hi : i < d) (b : Nat) :
    digit (w+1) i (reduce w d k (vec (w+1) (d*2^k) x)) ≤ b ↔
      ∀ j < 2^k, x (i+d*j) ≤ b := by
  induction k generalizing x with
  | zero =>
    rw [reduce,digitVec (by intro j hj; have := hx j hj; rw [pow_succ]; omega)
      (by simpa using hi)]
    simp
  | succ k ih =>
    have twice : d*2^(k+1) = d*2^k + d*2^k := by rw [pow_succ,←mul_assoc,mul_two]
    rw [twice] at hx
    let y := fun j => max (x j) (x (d*2^k+j))
    have hy (j) (hj : j < d*2^k) : y j < 2^w :=
      max_lt (hx _ (by omega)) (hx _ (by omega))
    rw [twice,reduce,half_eq hx,ih hy]
    have shift (j : Nat) : i+d*(2^k+j) = d*2^k+(i+d*j) := by rw [mul_add]; omega
    rw [pow_succ,mul_two]
    constructor
    · intro h j hj
      by_cases e : j < 2^k
      · exact (max_le_iff.mp (h j e)).1
      rw [show j = 2^k+(j-2^k) by omega,shift]
      exact (max_le_iff.mp (h (j-2^k) (by omega))).2
    · intro h j hj
      apply max_le (h j (by omega))
      rw [←shift]
      exact h _ (by omega)

#print axioms half_eq
#print axioms reduce_le
end Uniform2752InteriorBandLane
