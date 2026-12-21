import Uniform2754IncompleteSidePlaneBits
namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 1800000
variable {w n k s : ℕ} {f : ℕ → ℕ}

theorem bitWindow (x k s : ℕ) :
    x &&& ((2^k-1)*2^s) = (x / 2^s % 2^k) * 2^s := by
  have pos : 0 < (2:ℕ)^s := by positivity
  have lo := Nat.mod_lt x pos
  have e : 2^s * (x/2^s) + x%2^s = x := Nat.div_add_mod x _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  conv_lhs => lhs; rw [←e]
  rw [mul_comm _ (2^s),mul_comm _ (2^s)]
  rw [Nat.testBit_two_pow_mul_add _ lo]
  have bit (a : ℕ) : (2^s*a).testBit j =
      if j < s then (0:ℕ).testBit j else a.testBit (j-s) := by
    simpa only [Nat.add_zero] using (Nat.testBit_two_pow_mul_add a pos j)
  rw [bit,bit]
  split
  · simp
  rw [←Nat.testBit_and,Nat.and_two_pow_sub_one_eq_mod]

theorem upperMask (x k s : ℕ) (hx : x / 2^s < 2^k) :
    x &&& ((2^k-1)*2^s) = x / 2^s * 2^s := by
  rw [bitWindow,Nat.mod_eq_of_lt hx]

theorem windowShift (hw : 0 < w) (hk : k+s ≤ w) (hf : ∀ d < n, f d < 2^w) :
    (vec w n f >>> s) &&& (ones w n * ((1 <<< k)-1)) =
      vec w n (fun d => f d / 2^s % 2^k) := by
  have lim : 2^(k+s) ≤ 2^w := Nat.pow_le_pow_right (by decide) hk
  have small : (2^k-1)*2^s < 2^w := by
    rw [pow_add] at lim
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide))
      (by positivity)) lim
  have mask : ones w n * ((1 <<< k)-1) = vec w n (fun _ => 2^k-1) := by
    rw [onesEq w n hw,Nat.shiftLeft_eq,one_mul,mul_comm,times]
    simp
  have e : (vec w n f &&& ((ones w n * ((1 <<< k)-1)) <<< s)) =
      vec w n (fun d => f d / 2^s % 2^k) <<< s := by
    rw [mask,shiftVec,shiftVec,band hf (fun _ _ => small)]
    apply same
    intro d hd
    exact bitWindow _ _ _
  have z := congrArg (fun t : ℕ => t >>> s) e
  simpa only [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight] using z

theorem maskShift (hw : 0 < w) (hk : k+s ≤ w) (hf : ∀ d < n, f d < 2^(k+s)) :
    (vec w n f >>> s) &&& (ones w n * ((1 <<< k)-1)) =
      vec w n (fun d => f d / 2^s) := by
  have lim : 2^(k+s) ≤ 2^w := Nat.pow_le_pow_right (by decide) hk
  rw [windowShift hw hk (fun d hd => (hf d hd).trans_le lim)]
  apply same
  intro d hd
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add]
  exact hf d hd

theorem roundUpEq (hw : 0 < w) (hk : k+s ≤ w)
    (hf : ∀ d < n, f d + (2^s-1) < 2^(k+s)) :
    roundUp w n k s (vec w n f) =
      vec w n (fun d => (f d + (2^s-1)) / 2^s) := by
  have e : ones w n * ((1 <<< s)-1) = vec w n (fun _ => 2^s-1) := by
    rw [onesEq w n hw,Nat.shiftLeft_eq,one_mul,mul_comm,times]
    simp
  change ((vec w n f + ones w n * ((1 <<< s)-1)) >>> s) &&& _ = _
  rw [e,plus]
  exact maskShift hw hk hf

#print axioms roundUpEq
end Uniform2754.SideEval.Wide
