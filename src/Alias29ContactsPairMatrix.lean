import Alias29Radix
namespace Alias29.PairedMatrix
open Finset Radix
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000
variable {m n : ℕ} (R : ℕ) (a : Fin m → Fin n → ℕ) (b : Fin n → ℕ)
def left := ∑ i, ∑ j, a i j * R^(n*i.val+j.val)
def right := ∑ j, b j * R^(n-1-j.val)
def field (z k : ℕ) := z / R^k % R
def gemv (i : Fin m) := field R (left R a * right R b) (n*i.val+(n-1))
theorem field_eq (z k : ℕ) : field R z k = unpack R z k := by
  induction k generalizing z with
  | zero => simp [field,unpack]
  | succ k ih =>
    rw [unpack,←ih,field,field,Nat.div_div_eq_div_mul,pow_succ',mul_comm]

def amt (e : Fin m × Fin n × Fin n) := a e.1 e.2.1 * b e.2.2
def offset (e : Fin m × Fin n × Fin n) := n*e.1.val+e.2.1.val+(n-1-e.2.2.val)

theorem packed : left R a * right R b = pack R (amt a b) offset := by
  simp only [left,right,pack,Fintype.sum_prod_type,sum_mul,amt,offset,pow_add]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem offsetEq (i r : Fin m) (j k : Fin n) :
    offset (r,j,k) = n*i.val+(n-1) ↔ r=i ∧ j=k := by
  unfold offset
  simp only [Fin.ext_iff]
  constructor
  · intro h
    have e : r.val=i.val := by
      rcases lt_trichotomy r.val i.val with l|l|l
      · have u := Nat.mul_le_mul_left n l
        rw [Nat.mul_succ] at u
        omega
      · exact l
      have u := Nat.mul_le_mul_left n l
      rw [Nat.mul_succ] at u
      omega
    rw [e] at h
    omega
  rintro ⟨e,v⟩;rw [e,v];omega

theorem atRow (i : Fin m) : atDegree (amt a b) offset (n*i.val+(n-1)) = ∑ j, a i j*b j := by
  rw [atDegree,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,offsetEq,ite_and,amt]
  simp

theorem gemv_eq (h : (∑ i, ∑ j, a i j)*(∑ j,b j)<R) (i : Fin m) :
    gemv R a b i = ∑ j, a i j*b j := by
  rw [gemv,field_eq,packed,←atRow]
  refine recover _ _ _ (n*m+2*n+1) ?_ ?_ _ ?_
  · rintro ⟨r,j,k⟩
    have y := Nat.mul_le_mul_left n r.isLt.le
    simp only [offset]
    omega
  · simp only [sum_mul] at h;simpa only [Fintype.sum_prod_type,amt,mul_sum] using h
  have y := Nat.mul_le_mul_left n i.isLt.le
  omega
#print axioms gemv_eq
end Alias29.PairedMatrix
