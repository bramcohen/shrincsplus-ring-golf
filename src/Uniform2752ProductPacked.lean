import Uniform2752ProductBorrow
import Uniform2752FinalPProductCellCommon

namespace Uniform2752ProductBorrow
open Uniform2754.ChainCompact Alias29.Radix
open Uniform2754.ChainDetailed.Product.CellCommon
set_option autoImplicit false
set_option maxHeartbeats 2500000

def decreasing (x : Nat × Nat) : Bool :=
  decide (fieldAt 144 x.2 3 = x.1) &&
  borrow 48 (x.2 >>> 576) (x.2 >>> 432)

def enough (A : Nat) (x : Nat × Nat) : Bool :=
  decreasing x && decide (x.1 < 2^76) &&
  borrow 48 A (2^68 * (x.2 >>> 576))

theorem shifted (X k i : Nat) :
    fieldAt 144 (X >>> (144*k)) i = fieldAt 144 X (i+k) := by
  unfold fieldAt
  rw [← Nat.shiftRight_add, Nat.mul_add, Nat.add_comm (144*k)]

theorem positive_lane (x : Nat × Nat) (i : Nat) :
    fieldAt 144 (x.2 >>> 576) i = pairLane x (i+1) := by
  have h := shifted x.2 4 i
  rw [show i+4 = i+1+3 by omega] at h
  exact h

theorem anti_ok (x : Nat × Nat) (ok : decreasing x = true)
    (i : Nat) (hi : i < 48) :
    pairLane x (i+1) ≤ pairLane x i := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have h := borrow_le 48 _ _ b i hi
  rw [positive_lane, show 432 = 144*3 by decide, shifted] at h
  cases i with
  | zero => exact h.trans_eq (of_decide_eq_true a)
  | succ i => exact h

theorem scale_digit (X i : Nat)
    (h : ∀ k ≤ i, unpack (2^144) X k < 2^76) :
    unpack (2^144) (2^68 * X) i = 2^68 * unpack (2^144) X i := by
  induction i generalizing X with
  | zero =>
    have t := h 0 le_rfl
    simp only [unpack] at t ⊢
    omega
  | succ i ih =>
    have t := h 0 (Nat.zero_le _)
    simp only [unpack] at t
    have div : 2^68 * X / 2^144 = 2^68 * (X / 2^144) := by omega
    rw [unpack,unpack,div]
    exact ih _ (fun k hk => h (k+1) (by omega))

theorem enough_ok (A : Nat) (x : Nat × Nat) (ok : enough A x = true)
    (i : Nat) (hi : i < 48) :
    fieldAt 144 A i ≤ 2^68 * pairLane x (i+1) := by
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have top : x.1 < 2^76 := of_decide_eq_true b
  have bound : ∀ k ≤ 48, pairLane x k < 2^76 := by
    intro k
    induction k with
    | zero => exact fun _ => top
    | succ k ih =>
      intro hk
      exact lt_of_le_of_lt (anti_ok x a k hk) (ih (by omega))
  refine (borrow_le 48 _ _ c i hi).trans_eq ?_
  rw [← positive_lane,fieldAt_eq,fieldAt_eq]
  apply scale_digit
  intro k hk
  rw [← fieldAt_eq,positive_lane]
  exact bound _ (by omega)

def anti (x : Nat × Nat) := (List.range 48).all fun i =>
  decide (pairLane x (i+1) ≤ pairLane x i)

def step (A : Nat) (x : Nat × Nat) := (List.range 48).all fun i =>
  decide (fieldAt 144 A i ≤ 2^68 * pairLane x (i+1))

theorem anti_eq (x : Nat × Nat) : (decreasing x || anti x) = anti x := by
  cases h : decreasing x with
  | false => rfl
  | true =>
    have e : anti x = true := List.all_eq_true.mpr fun i hi =>
      decide_eq_true (anti_ok x h i (List.mem_range.mp hi))
    simp only [e, Bool.true_or]

theorem step_eq (A : Nat) (x : Nat × Nat) : (enough A x || step A x) = step A x := by
  cases h : enough A x with
  | false => rfl
  | true =>
    have e : step A x = true := List.all_eq_true.mpr fun i hi =>
      decide_eq_true (enough_ok A x h i (List.mem_range.mp hi))
    simp only [e, Bool.true_or]

#print axioms shifted
#print axioms positive_lane
#print axioms anti_ok
#print axioms scale_digit
#print axioms enough_ok
#print axioms anti_eq
#print axioms step_eq
end Uniform2752ProductBorrow
