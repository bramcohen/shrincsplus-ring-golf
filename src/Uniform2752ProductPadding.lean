import Uniform2752ProductPacked

namespace Uniform2752ProductBorrow
open Uniform2754.ChainCompact Alias29.Radix
open Uniform2754.ChainDetailed.Product.CellCommon
set_option autoImplicit false
set_option maxHeartbeats 2500000

def rep : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 2^144 * rep n

def copies (X v n : Nat) : Bool :=
  decide (v < 2^144) && decide (X % ((2^144)^n) = v * rep n)

theorem copies_ok (X v n : Nat) (h : copies X v n = true)
    (i : Nat) (hi : i < n) : fieldAt 144 X i = v := by
  rw [fieldAt_eq]
  simp only [copies, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨hv, e⟩ := h
  induction n generalizing X i with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', rep, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm v (2^144)] at e
    cases i with
    | zero =>
      have t := congrArg (fun z : Nat => z % (2^144)) e
      simp only [Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv] at t
      exact t
    | succ i =>
      have t := congrArg (fun z : Nat => z / (2^144)) e
      simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (by decide : 0 < 2^144),
        Nat.div_eq_of_lt hv, zero_add] at t
      rw [unpack]
      apply ih <;> first | exact t | omega

def pads (x : Nat × Nat) : Bool :=
  copies x.2 x.1 4 &&
  copies (x.2 >>> (144*52)) (fieldAt 144 x.2 51) 20

def originalPads (x : Nat × Nat) : Bool :=
  (List.range 72).all fun k => decide (fieldAt 144 x.2 k =
    pairLane x (if k < 4 then 0 else min 48 (k - 3)))

theorem pads_ok (x : Nat × Nat) (h : pads x = true)
    (k : Nat) (hk : k < 72) : fieldAt 144 x.2 k =
    pairLane x (if k < 4 then 0 else min 48 (k - 3)) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  by_cases lo : k < 4
  · rw [if_pos lo]
    exact copies_ok _ _ _ a k lo
  rw [if_neg lo]
  by_cases mid : k ≤ 51
  · rw [min_eq_right (show k - 3 ≤ 48 by omega), pairLane, if_neg (show k - 3 ≠ 0 by omega),
      show k - 3 + 3 = k by omega]
  rw [min_eq_left (show 48 ≤ k - 3 by omega)]
  have t := copies_ok _ _ _ b (k-52) (by omega)
  rw [shifted, show k - 52 + 52 = k by omega] at t
  exact t

theorem pads_eq (x : Nat × Nat) :
    (pads x || originalPads x) = originalPads x := by
  cases h : pads x with
  | false => rfl
  | true =>
    have e : originalPads x = true := List.all_eq_true.mpr fun k hk =>
      decide_eq_true (pads_ok x h k (List.mem_range.mp hk))
    simp only [e, Bool.true_or]

#print axioms copies_ok
#print axioms pads_ok
#print axioms pads_eq
end Uniform2752ProductBorrow
