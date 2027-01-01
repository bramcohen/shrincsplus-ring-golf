import HT3FrameRows2752

/-! Statement and proofs; built by the lead before landing.

Every tip row of the top tree has room for exactly five lazy records, so a nonce counted below the capacity is below five. -/
namespace Alias29.U2752.HT3.Frames
set_option autoImplicit false

theorem tip_capacity {j : Nat} (lo : 412 ≤ j) : capacity j = 5 := by
  unfold capacity Uniform2752.Top.cap
  rw [if_neg (by omega), if_neg (by omega)]

theorem tip_nonce_lt {j n : Nat} (lo : 412 ≤ j) (room : n < capacity j) : n < 5 := by
  rw [tip_capacity lo] at room
  exact room

#print axioms tip_capacity
#print axioms tip_nonce_lt
end Alias29.U2752.HT3.Frames
