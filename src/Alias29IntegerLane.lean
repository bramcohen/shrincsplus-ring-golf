import Alias29IntegerRound
namespace Alias29.Integer
open Finset Radix Convolve
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 65000
def size (a : Kernel) (v : ℕ) := (∑ j, a j) * (∑ i : Fin 83, unpack B v (knots i))
theorem readDot (a : Kernel) (v spent r : ℕ) (hv : v < B^66) (hs : spent ≤ 6)
    (hr : r < 65) (hc : size a v < B) :
    unpack B (lane (18-spent) (reversed B a) (Integer.padded v)) r =
      dot a (unpack B v) spent (r+1) := by
  rw [readLane _ _ _ _ hr,paddedEq _ hv,show 18-spent+r=17+(r+1)-spent by omega]
  exact Convolve.read _ a _ hc _ _ hs hr
theorem pairDot (a c : Kernel) (v spent r : ℕ) (hv : v < B^66) (hs : spent ≤ 6)
    (hn : 0 < spent) (hr : r < 65) (hc : size a v + size c v < B) :
    unpack B (lane (18-spent+1) (reversed B a*B+reversed B c) (Integer.padded v)) r =
      dot a (unpack B v) spent (r+1) + dot c (unpack B v) (spent-1) (r+1) := by
  let A := reversed B a * Convolve.padded B (unpack B v)
  let C := reversed B c * Convolve.padded B (unpack B v)
  have small (p : Kernel) (s : size p v < B) (i : ℕ) (hi : i < 94) :
      unpack B (reversed B p * Convolve.padded B (unpack B v)) i ≤ size p v := by
    have m : ∑ x, product p (unpack B v) x = size p v := Convolve.mass _ _
    rw [multiply,recover _ _ _ 94 _ (m.trans_lt s) _ hi,←m,atDegree]
    · exact sum_le_sum_of_subset (filter_subset _ _)
    · intro x; simp only [exponent,flipAt];omega
  have carry (i : ℕ) (hi : i ≤ 18-spent+1+r) :
      unpack B (A*B) i + unpack B C i < B := by
    have h : unpack B (A*B) i ≤ size a v := by
      cases i with
      | zero => simp [unpack]
      | succ i =>
        rw [unpack,Nat.mul_div_cancel _ (by decide : 0 < B)]
        exact small a (by omega) _ (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add h (small c (by omega) _ (by omega))) hc
  rw [readLane _ _ _ _ hr,paddedEq _ hv,add_mul,mul_right_comm (reversed B a) B,
    addAt _ _ _ _ carry,show 18-spent+1+r=17+(r+1)-spent+1 by omega,unpack,
    Nat.mul_div_cancel _ (by decide : 0 < B)]
  exact congrArg₂ (· + ·) (Convolve.read B a _ (show size a v < B by omega) _ _ hs hr)
    (by rw [show 17+(r+1)-spent+1=17+(r+1)-(spent-1) by omega]
        exact Convolve.read B c _ (show size c v < B by omega) _ _ (by omega) hr)
#print axioms pairDot
end Alias29.Integer
