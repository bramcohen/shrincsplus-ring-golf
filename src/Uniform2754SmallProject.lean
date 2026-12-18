import Uniform2754SmallContract
namespace Uniform2754.Small.Digits
open Finset ChainActive
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option exponentiation.threshold 50000

def monomial (s a c : ℕ) : ℤ := (cell:ℤ)^a * ((cell:ℤ)^(s+1))^c

def linear (s : ℕ) (f : ℕ → ℕ → ℤ) :=
  ∑ c ∈ range (s+1), ∑ a ∈ range (s+1), f a c * monomial s a c

def project (s : ℕ) (I : Integral) (S : Finset ℕ) (j : ℕ) (drop : Bool) :=
  linear s fun a c => if (if drop then a+c < s else a+c ≤ s) then I S a c j else 0

def whole (s : ℕ) (I : Integral) (S : Finset ℕ) :=
  ∑ j ∈ range 12, project s I S j false
def kept (s : ℕ) (I : Integral) (S : Finset ℕ) :=
  ∑ j ∈ range 12, project s I S j true * (base:ℤ)^(j+1)
def alternate (f : Finset ℕ → ℤ) :=
    f ∅ - f {1} - f {2} - f {3} + f {1,2} + f {1,3} + f {2,3} - f {1,2,3}

theorem raw_zero (s n : ℕ) (I : Integral) :
    linear s (fun a c => raw s n I a c 0) = whole s I ∅ := by
  simp only [whole,project,linear,raw,ite_true,ite_false]
  rw [sum_comm (s:=range 12)]
  apply sum_congr rfl
  intro c _
  rw [sum_comm (s:=range 12)]
  apply sum_congr rfl
  intro a _
  split <;> simp_all [sum_mul]

theorem raw_tail (s n : ℕ) (I : Integral) (j : ℕ) :
    linear s (fun a c => raw s n I a c (j+1)) =
      if 0<n then alternate (fun S => project s I S j true) else 0 := by
  by_cases hn : 0<n
  · rw [if_pos hn]
    simp only [linear,alternate,project, ←sum_sub_distrib, ←sum_add_distrib, ←add_mul, ←sub_mul]
    apply sum_congr rfl; intro c _
    apply sum_congr rfl; intro a _
    by_cases h : a+c < s
    · simp [raw,ChainActive.signed,h.le,h,hn,show 0 < s-a-c by omega]
    · simp [raw,ChainActive.signed,h,show ¬0 < s-a-c by omega]
  simp [hn,linear,raw,ChainActive.signed]

theorem projection (s n : ℕ) (I : Integral) :
    combine s n I = whole s I ∅ + if 0<n then alternate (kept s I) else 0 := by
  have regroup : combine s n I =
      ∑ j ∈ range 13, linear s (fun a c => raw s n I a c j) * (base:ℤ)^j := by
    simp only [combine,linear,sum_mul]
    rw [sum_comm (s:=range 13)]
    apply sum_congr rfl; intro c _
    rw [sum_comm (s:=range 13)]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro j _
    unfold monomial;ring
  rw [regroup,show 13=12+1 by rfl,sum_range_succ',raw_zero,pow_zero,mul_one,add_comm]
  simp_rw [raw_tail]
  split <;> simp_all only [kept,alternate, ↓reduceIte, zero_mul,sum_const_zero,
    add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

#print axioms projection
end
end Uniform2754.Small.Digits
