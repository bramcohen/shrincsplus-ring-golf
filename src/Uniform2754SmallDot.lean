import Uniform2754SmallTest
namespace Uniform2754.Small.Packed
open Finset
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 50000

def totalN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => totalN f n + f n

theorem totalNeq (f : ℕ → ℕ) (n : ℕ) : totalN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [totalN]
  | succ n ih => rw [totalN,ih,sum_range_succ]

def dot (a t : ℕ → ℕ) (n : ℕ) :=
  totalN (fun i => a i * t i * 12321^(n-i) * 10000^i) (n+1)

def ceilDiv (p q : ℕ) := (p+q-1)/q

theorem ceil_bound (p q : ℕ) (hq : 0 < q) : p ≤ ceilDiv p q * q := by
  have h := Nat.mod_add_div (p+q-1) q
  have hl := Nat.mod_lt (p+q-1) hq
  unfold ceilDiv
  rw [Nat.mul_comm _ q]
  omega

def rounded (a t : ℕ → ℕ) (n D : ℕ) := ceilDiv (dot a t n) (D * 10000^n)
def bill (a t : ℕ → ℕ) (n D U : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), (a i:ℚ)/D * ((t i:ℚ)/U * (((111:ℚ)/100)^2)^(n-i))

theorem identity (a t : ℕ → ℕ) (n D U : ℕ) (hd : 0 < D) (hu : 0 < U) :
    bill a t n D U * (D * 10000^n * U) = (dot a t n:ℚ) := by
  unfold bill dot
  rw [sum_mul,totalNeq,Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  have h : n-i+i=n := Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))
  have e : (10000:ℚ)^n=10000^(n-i)*10000^i := by rw [←pow_add,h]
  rw [e, show ((111:ℚ)/100)^2=12321/10000 by norm_num,div_pow]
  push_cast
  field_simp

theorem dot_bound (a t : ℕ → ℕ) (n D U : ℕ) (hd : 0 < D) (hu : 0 < U) :
    bill a t n D U ≤ (rounded a t n D:ℚ)/U := by
  have e := (Nat.cast_le (α:=ℚ)).mpr (ceil_bound (dot a t n) (D*10000^n) (by positivity))
  rw [←identity a t n D U hd hu] at e
  push_cast at e
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a:=((D:ℚ)*10000^n)) _ (by positivity)
  unfold rounded; convert e using 1 <;> ring

#print axioms dot_bound
end Uniform2754.Small.Packed
