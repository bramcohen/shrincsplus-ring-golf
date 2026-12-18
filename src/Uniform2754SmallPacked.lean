import Uniform2754SmallSelect
import Alias29FieldOps
namespace Uniform2754.Small.Packed
open Alias29.Radix
noncomputable section
set_option maxHeartbeats 2000000

/-- The word stores prices in reverse order. After j selections the top
N-j+1 fields are meaningful and every lower field is still carry-free. -/
structure Valid (R N j M D x : ℕ) (f : ℕ → ℚ) : Prop where
  bound : ∀ i ≤ N, unpack R x i ≤ M
  exactAt : ∀ i, j ≤ i → i ≤ N → (unpack R x i : ℚ) = D * f (N-i)

variable {R N j M D x : ℕ} {f : ℕ → ℚ}

theorem digit (hr : 0 < R) (p q : ℕ) (h : ∀ i ≤ N, unpack R x i ≤ M)
    (fit : (p+q)*M < R) (i : ℕ) (hi : i ≤ N) :
    unpack R ((q+p*R)*x) i =
    q * unpack R x i + p * (if i=0 then 0 else unpack R x (i-1)) := by
  have shift (k : ℕ) : unpack R (R*x) k =
      if k=0 then 0 else unpack R x (k-1) := by
    cases k with
    | zero => simp [unpack]
    | succ k => simp [unpack,Nat.mul_div_cancel_left _ hr]
  have right (k : ℕ) (hk : k ≤ N) : unpack R (R*x) k ≤ M := by
    rw [shift];split
    · omega
    · exact h _ (by omega)
  have a (k : ℕ) (hk : k ≤ N) : q * unpack R x k + p * unpack R (R*x) k < R := by
    apply lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_left q (h k hk))
      (Nat.mul_le_mul_left p (right k hk)))
    rw [←Nat.add_mul,Nat.add_comm q]
    exact fit
  have b (k : ℕ) (hk : k ≤ N) : unpack R (q*x) k = q * unpack R x k :=
    scaleAt _ _ _ _ fun l hl => by have := a l (by omega); omega
  have c (k : ℕ) (hk : k ≤ N) : unpack R (p*(R*x)) k = p * unpack R (R*x) k :=
    scaleAt _ _ _ _ fun l hl => by have := a l (by omega); omega
  rw [Nat.add_mul, Nat.mul_assoc p, addAt, b _ hi,c _ hi,shift]
  intro k hk
  rw [b k (by omega),c k (by omega)]
  exact a k (by omega)

theorem advance (v : Valid R N j M D x f) (p q : ℕ) (hq : 0 < q)
    (fit : (p+q)*M < R) :
    Valid R N (j+1) ((p+q)*M) (q*D) ((q+p*R)*x) (addOwner ((p:ℚ)/q) f) := by
  have hr : 0 < R := by omega
  constructor
  · intro i hi
    rw [digit hr p q v.bound fit i hi,Nat.add_comm p q,Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (v.bound i hi)) (Nat.mul_le_mul_left _ ?_)
    split
    · omega
    · exact v.bound _ (by omega)
  intro i hji hi
  rw [digit hr p q v.bound fit i hi,if_neg (by omega)]
  push_cast
  rw [v.exactAt _ (by omega) hi, v.exactAt (i-1) (by omega) (by omega),
    show N-(i-1)=N-i+1 by omega,addOwner]
  have qn : (q:ℚ) ≠ 0 := by positivity
  field_simp

theorem iter (v : Valid R N j M D x f) (p q t : ℕ) (hq : 0 < q)
    (fit : (p+q)^t*M < R) :
    Valid R N (j+t) ((p+q)^t*M) (q^t*D) ((q+p*R)^t*x) (many ((p:ℚ)/q) t f) := by
  induction t with
  | zero => simpa [many]
  | succ t ih =>
    rw [pow_succ',mul_assoc] at fit
    have le := Nat.le_mul_of_pos_left ((p+q)^t*M) (show 0 < p+q by omega)
    rw [many_succ,pow_succ',pow_succ',pow_succ',mul_assoc,mul_assoc,mul_assoc,← Nat.add_assoc]
    exact advance (ih (lt_of_le_of_lt le fit)) p q hq fit

#print axioms iter
end
end Uniform2754.Small.Packed
