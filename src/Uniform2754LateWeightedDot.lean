import Mathlib.Algebra.BigOperators.Ring.Finset
import Uniform2754HighEndpointPolynomial

/-! Encode a nonnegative linear combination of profile coefficients as
one digit of a product. The reverse polynomial can be shared by all
profiles on the same grid. -/
namespace Uniform2754.EndColumn
open Finset

theorem Column.place {B d x c w : ℕ} (p : Column B d x c w) (i : ℕ) :
    Column B (d+i) (B^i*x) c w := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact ih.shift

variable {I : Type} (S : Finset I) (d f : I → ℕ)

def reversePoly (B n : ℕ) := ∑ i ∈ S, f i * B^(n-d i)

theorem reverse_read (B a h z n : ℕ)
    (deg : ∀ i ∈ S, d i ≤ n) (small : (∑ i ∈ S, f i) * 9^n < B) :
    reversePoly S d f B n * poly B a h z n / B^n % B =
      ∑ i ∈ S, f i * elem a h z n (d i) := by
  rw [reversePoly,sum_mul]
  refine Column.read ?_ small
  rw [sum_mul]
  simp only [mul_assoc]
  apply Column.sum
  intro i hi
  have e := (poly_column B a h z n (d i)).place (n-d i)
  rw [Nat.add_sub_of_le (deg i hi)] at e
  exact e.scale (f i)

#print axioms reverse_read
end Uniform2754.EndColumn
