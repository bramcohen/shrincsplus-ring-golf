import ShrinkCarry2752

/-! Shrink2752.md, The cap-six step without a sentinel bound. -/
namespace ShrinkCarry2752
set_option autoImplicit false
set_option exponentiation.threshold 10000

def scaleMask : Nat := (2^144 - 2^68) * ((2^(144*48)-1)/(2^144-1))

def scaled (x : Nat) := (x <<< 68) &&& scaleMask

theorem scaleMask_low : ∀ i : Fin 48, lane 144 scaleMask i.val % 2^68 = 0 := by
  decide +kernel

theorem lane_bit (x i t : Nat) :
    (lane 144 x i).testBit t = (decide (t < 144) && x.testBit (144*i+t)) := by
  rw [lane, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem scaled_eq (x i : Nat) (hi : i < 48) :
    lane 144 (scaled x) i = (lane 144 x i <<< 68) &&& lane 144 scaleMask i := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, lane_bit, scaled, Nat.testBit_and]
  by_cases h : t < 68
  · have e := congrArg (fun n : Nat => n.testBit t) (scaleMask_low ⟨i,hi⟩)
    simp only [Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and, Nat.zero_testBit] at e
    change (lane 144 scaleMask i).testBit t = false at e
    rw [e, Bool.and_false]
    rw [lane_bit, decide_eq_true (show t < 144 by omega), Bool.true_and] at e
    rw [e, Bool.and_false, Bool.and_false]
  · rw [lane_bit, lane_bit, Nat.testBit_shiftLeft]
    by_cases u : t < 144
    · simp only [decide_eq_true u, decide_eq_true (show t ≥ 68 by omega),
        decide_eq_true (show 144*i+t ≥ 68 by omega), decide_eq_true (show t-68 < 144 by omega),
        Bool.true_and, show 144*i+t-68 = 144*i+(t-68) by omega]
    · simp [u]

theorem scaled_le (x i : Nat) (hi : i < 48) :
    lane 144 (scaled x) i ≤ 2^68 * lane 144 x i := by
  rw [scaled_eq x i hi, Nat.mul_comm, ← Nat.shiftLeft_eq]
  exact Nat.and_le_left

#print axioms scaleMask_low
#print axioms lane_bit
#print axioms scaled_eq
#print axioms scaled_le
end ShrinkCarry2752
