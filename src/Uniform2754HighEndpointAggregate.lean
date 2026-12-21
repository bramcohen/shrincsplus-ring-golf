import Uniform2754HighEndpointPolynomial

/-! All degree moments as digits of a single natural number. -/
namespace Uniform2754.EndColumn
open Finset

def aggregate (num : List ℕ) (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  ∑ a ∈ range (n+1), ∑ h ∈ range 4, ∑ z ∈ range 2,
    num.getD (a*8+h*2+z) 0 * f a h z

def stream (f : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | k+1, i, v =>
    (∑ h ∈ range 4, ∑ z ∈ range 2, v.getD (h*2+z) 0 * f i h z) +
      stream f k (i+1) (v.drop 8)

theorem stream_eq (f : ℕ → ℕ → ℕ → ℕ) (k i : ℕ) (v : List ℕ) :
    stream f k i v = ∑ a ∈ range k, ∑ h ∈ range 4, ∑ z ∈ range 2,
      v.getD (a*8+h*2+z) 0 * f (i+a) h z := by
  induction k generalizing i v with
  | zero => simp [stream]
  | succ k ih =>
    rw [stream,ih,add_comm]
    conv_rhs => rw [sum_range_succ']
    simp only [zero_mul,zero_add,add_zero]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun h _ => sum_congr rfl fun z _ => ?_
    simp only [List.getD,List.getElem?_drop]
    rw [show 8+(a*8+h*2+z) = (a+1)*8+h*2+z by omega, show i+1+a = i+(a+1) by omega]

def encoded (num : List ℕ) (n : ℕ) :=
  stream (fun a h z => poly radix a h z n) (n+1) 0 num

def bound (num : List ℕ) (n : ℕ) :=
  stream (fun _ _ _ => 9^n) (n+1) 0 num

def moment (num : List ℕ) (n d : ℕ) :=
  encoded num n / radix^d % radix * d.factorial

theorem decode (num : List ℕ) (n d : ℕ) (ok : bound num n < radix) :
    moment num n d = aggregate num n (fun a h z => elem a h z n d) * d.factorial := by
  unfold moment
  congr 1
  apply Column.read _ ok
  unfold encoded bound aggregate
  simp only [stream_eq,zero_add]
  refine Column.sum _ _ _ _ fun a _ => Column.sum _ _ _ _ fun h _ =>
    Column.sum _ _ _ _ fun z _ => ?_
  exact (poly_column _ _ _ _ _ _).scale _

#print axioms decode
end Uniform2754.EndColumn
