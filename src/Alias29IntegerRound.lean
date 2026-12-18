import Alias29IntegerPad
namespace Alias29.Integer
open Finset Radix
set_option maxHeartbeats 1900000
set_option exponentiation.threshold 70000
theorem roundEq (x : ℕ) : rounded x = ceilVector W 65 192 x := by
  unfold rounded ceilVector rescale Radix.mask
  change _ = ((x + encode B 65 (fun _ => S-1)) >>> 192) &&&
    encode B 65 (fun _ => 2^(W-192)-1)
  rw [repeated _ _ (by decide),repeated _ _ (by decide),mul_comm (S-1),mul_comm (2^(W-192)-1)]
  rfl
theorem readRound (x i : ℕ) (hi : i < 65)
    (h : ∀ j ≤ i, unpack B x j + (S-1) < B) :
    unpack B (rounded x) i = ceil (unpack B x i) S := by
  rw [roundEq]
  exact ceilAt W 65 192 x i (by decide) hi h
theorem finishEq (v : Triple) :
    finish v = (ceil v.zero S + v.flat) + B * (rounded v.many + ones*v.flat) := by
  rw [finish,Nat.shiftLeft_eq]
  unfold B
  ring
theorem readBase (v : Triple) (h : ceil v.zero S + v.flat < B) :
    unpack B (finish v) 0 = ceil v.zero S + v.flat := by
  rw [finishEq,unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem readFinish (v : Triple) (i : ℕ) (hi : i < 65)
    (h0 : ceil v.zero S + v.flat < B)
    (hp : ∀ j ≤ i, unpack B v.many j + (S-1) < B)
    (hc : ∀ j ≤ i, ceil (unpack B v.many j) S + v.flat < B) :
    unpack B (finish v) (i+1) = ceil (unpack B v.many i) S + v.flat := by
  have hf : v.flat < B := lt_of_le_of_lt (Nat.le_add_left _ _) h0
  have e (j : ℕ) (hj : j < 65) : unpack B (ones*v.flat) j = v.flat := by
    have he : ones*v.flat = encode B 65 (fun _ => v.flat) := by
      rw [repeated _ _ (by decide),mul_comm]; rfl
    rw [he,extract _ (by decide) _ _ (fun _ _ => hf) j hj]
  rw [finishEq,unpack,Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt h0,zero_add,
    addAt,readRound _ _ hi hp,e i hi]
  intro j hj
  rw [readRound _ _ (hj.trans_lt hi) (fun k hk => hp k (hk.trans hj)),e j (hj.trans_lt hi)]
  exact hc j hj
#print axioms readFinish
end Alias29.Integer
