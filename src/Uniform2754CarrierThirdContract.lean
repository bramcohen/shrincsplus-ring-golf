import Uniform2754CarrierThird
import Mathlib.Algebra.Polynomial.Coeff

/-! The current charge may be any function of total reuse. Extract
one coefficient at a time before applying that function, so that it
may encode admissibility, returns, and the output load cutoff. -/
namespace Uniform2754.CarrierThird
open Finset Polynomial
noncomputable section
variable {R : Type*} [CommSemiring R]
set_option maxHeartbeats 1500000

theorem split_coeff (A D E : R) (ha : A = D+E) (b c t : ℕ) :
    (∑ j ∈ range (b+1), ∑ l ∈ range (c+1),
      if j+l=t then (b.choose j : R) * c.choose l * A^(b-j) * D^(c-l) else 0) =
    ∑ u ∈ range (b+1), ∑ r ∈ range (b-u+c+1),
      if r=t then (b.choose u : R) * E^u * (b-u+c).choose r * D^(b-u+c-r) else 0 := by
  let P : R[X] := (C A + X)^b * (C D + X)^c
  have left : P = ∑ j ∈ range (b+1), ∑ l ∈ range (c+1),
      C ((b.choose j : R) * c.choose l * A^(b-j) * D^(c-l)) * X^(j+l) := by
    unfold P
    rw [add_comm (C A),add_comm (C D),add_pow,add_pow,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [map_mul,map_pow,map_natCast,pow_add]
    ring
  have right : P = ∑ u ∈ range (b+1), ∑ r ∈ range (b-u+c+1),
      C ((b.choose u : R) * E^u * (b-u+c).choose r * D^(b-u+c-r)) * X^r := by
    rw [show P = _ from reuse (C A) (C D) (C E) X (by rw [ha,map_add]) b c]
    refine sum_congr rfl fun u _ => sum_congr rfl fun r _ => ?_
    simp only [map_mul,map_pow,map_natCast]
    ring
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,eq_comm] using
    congrArg (fun Q : R[X] => Q.coeff t) (left.symm.trans right)

theorem split_weight (A D E : R) (ha : A = D+E) (b c : ℕ) (f : ℕ → R) :
    (∑ j ∈ range (b+1), ∑ l ∈ range (c+1),
      (b.choose j : R) * c.choose l * A^(b-j) * D^(c-l) * f (j+l)) =
    ∑ u ∈ range (b+1), ∑ r ∈ range (b-u+c+1),
      (b.choose u : R) * E^u * (b-u+c).choose r * D^(b-u+c-r) * f r := by
  have eq := sum_congr (s₁:=range (b+c+1)) rfl fun t _ =>
    congrArg (· * f t) (split_coeff A D E ha b c t)
  simp only [sum_mul,ite_mul,zero_mul] at eq
  rw [sum_comm,sum_comm (s:=range (b+c+1)) (t:=range (b+1))] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    have mem : j+l < b+c+1 := by simp only [mem_range] at *; omega
    simp [mem]
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r hr => ?_
    have mem : r < b+c+1 := by simp only [mem_range] at hr; omega
    simp [mem]

#print axioms split_weight
end
end Uniform2754.CarrierThird
