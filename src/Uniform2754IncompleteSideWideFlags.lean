import Uniform2754IncompleteSideWidePack
namespace Uniform2754.SideEval.Wide
set_option maxHeartbeats 1600000
variable {w n : ℕ} {f g : ℕ → ℕ}

theorem topBit (x : ℕ) (lim : x < 131072) :
    x &&& 65536 = (if 65536 ≤ x then 1 else 0)*65536 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show (65536:ℕ) = 2^16 by decide,Nat.testBit_two_pow]
  by_cases e : 65536 ≤ x
  · rw [if_pos (show 2^16 ≤ x from e),one_mul,Nat.testBit_two_pow]
    by_cases h : 16 = i
    · subst i
      simp [Nat.testBit_eq_decide_div_mod_eq]
      omega
    simp [h]
  rw [if_neg (show ¬2^16 ≤ x from e),zero_mul]
  by_cases h : 16 = i
  · subst i
    simp [Nat.testBit_eq_decide_div_mod_eq]
    omega
  simp [h]

theorem flagsEq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 131072) :
    flags (ones w n) (vec w n f) = vec w n (fun i => if 65536 ≤ f i then 1 else 0) := by
  have big : 131072 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have mask : ones w n <<< 16 = vec w n (fun _ => 65536) := by
    rw [Nat.shiftLeft_eq,onesEq w n (by omega),mul_comm,times]
  have ef : (vec w n f &&& vec w n (fun _ => 65536)) =
      65536 * vec w n (fun i => if 65536 ≤ f i then 1 else 0) := by
    rw [band (fun i hi => (hf i hi).trans_le big) (fun _ _ => by omega),times]
    apply same
    intro i hi
    rw [topBit _ (hf i hi),mul_comm]
  rw [flags,mask,ef,Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (by decide : 0 < 65536)

theorem maskLow (x y : ℕ) (hx : x < 65536) (hy : y < 65536) :
    (65536+x-y) &&& ((if 65536 ≤ 65536+x-y then 1 else 0)*65535) = x-y := by
  split
  · rw [one_mul,show (65535:ℕ) = 2^16-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [zero_mul,Nat.and_zero]
  omega

theorem sub0Eq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 65536) (hg : ∀ i < n, g i < 65536) :
    sub0 (ones w n) (vec w n f) (vec w n g) = vec w n (fun i => f i-g i) := by
  have big : 131072 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have z : (ones w n <<< 16) + vec w n f - vec w n g =
      vec w n (fun i => 65536+f i-g i) := by
    rw [Nat.shiftLeft_eq,onesEq w n (by omega),mul_comm,times,plus,minus]
    intro i hi
    have := hg i hi
    omega
  have lim (i) (hi : i < n) : 65536+f i-g i < 131072 := by
    have := hf i hi
    omega
  simp only [sub0,z,flagsEq hw lim]
  rw [mul_comm,times,band (fun i hi => (lim i hi).trans_le big)]
  · apply same
    intro i hi
    rw [mul_comm 65535]
    exact maskLow _ _ (hf i hi) (hg i hi)
  intro i hi
  split <;> omega

def reduceDigit (x : ℕ) := if x < 2049 then x else x-2049

theorem reduceEq (hw : 17 ≤ w) (hf : ∀ i < n, f i < 6147) :
    reduceW (ones w n) (vec w n f) = vec w n (fun i => reduceDigit (f i)) := by
  have z : vec w n f + ones w n * (65536-2049) =
      vec w n (fun i => f i + 63487) := by
    rw [onesEq w n (by omega),mul_comm,times,plus]
  have lim (i) (hi : i < n) : f i + 63487 < 131072 := by
    have := hf i hi
    omega
  rw [reduceW,z,flagsEq hw lim,mul_comm _ 2049,times,minus]
  · apply same
    intro i hi
    unfold reduceDigit
    split_ifs <;> omega
  intro i hi
  split <;> omega

theorem reduceMod (hw : 17 ≤ w) (hf : ∀ i < n, f i < 4098) :
    reduceW (ones w n) (vec w n f) = vec w n (fun i => f i % 2049) := by
  rw [reduceEq hw (fun i hi => (hf i hi).trans (by decide : 4098 < 6147))]
  apply same
  intro i hi
  have := hf i hi
  unfold reduceDigit
  split <;> omega

#print axioms reduceMod
#print axioms sub0Eq
end Uniform2754.SideEval.Wide
