import Uniform2754IncompleteD1StripeMask

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Uniform2754.SideEval.Wide (Below weightedLaneSum)

def stripeScale (w t n : ℕ) (a : ℕ → ℕ) (x : ℕ) :=
  foldNat (fun j => (x &&& stripeMask w t n (fun i => (a i).testBit j)) <<< j) 5

theorem stripeFive (a : ℕ) (ha : a < 32) :
    (∑ j ∈ range 5, if a.testBit j then 2^j else 0) = a := by
  have h : ∀ i : Fin 32,
      foldNat (fun j => if i.val.testBit j then 2^j else 0) 5 = i.val := by decide +kernel
  rw [←foldNatSum]
  exact h ⟨a,ha⟩

theorem stripeRead {w t b x : ℕ} (ht : 0 < t) (pad : b+5 ≤ w)
    (src : Below w (2^b) x) (n : ℕ) (a : ℕ → ℕ) (ha : ∀ i < t, a i < 32) :
    Below w (2^(b+5)) (stripeScale w t n a x) ∧
    ∀ i, digit w i (stripeScale w t n a x) =
      if i < n*t then a (i%t) * digit w i x else 0 := by
  let y := fun j => x &&& stripeMask w t n (fun i => (a i).testBit j)
  have val (i : ℕ) : (∑ j ∈ range 5, 2^j * digit w i (y j)) =
      if i < n*t then a (i%t) * digit w i x else 0 := by
    simp only [y,stripeKeep (by omega : 0 < w) ht]
    split
    next h =>
      conv_rhs => lhs; rw [←stripeFive _ (ha _ (Nat.mod_lt i ht))]
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      cases e : (a (i%t)).testBit j <;> simp [h]
    next h => simp [h]
  have cap (i : ℕ) : (∑ j ∈ range 5, 2^j * digit w i (y j)) < 2^(b+5) := by
    rw [val,pow_add,Nat.mul_comm (2^b)]
    split
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (ha _ (Nat.mod_lt i ht)).le)
        (Nat.mul_lt_mul_of_pos_left (src i) (by decide : 0 < (2:ℕ)^5))
    positivity
  have rd (i : ℕ) : digit w i (stripeScale w t n a x) =
      ∑ j ∈ range 5, 2^j * digit w i (y j) := by
    rw [stripeScale,foldNatSum]
    simp only [Nat.shiftLeft_eq,Nat.mul_comm _ (2^_)]
    exact weightedLaneSum _ _ y w (fun d => (cap d).trans_le (Nat.pow_le_pow_right (by decide) pad)) i
  exact ⟨fun i => by rw [rd]; exact cap i, fun i => (rd i).trans (val i)⟩

#print axioms stripeRead
end Uniform2754.D1.Fresh
