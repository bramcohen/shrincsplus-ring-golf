import SignOwnerPathCode

/-! Statement and proofs; built by the lead before landing.

The owner climb takes the left child exactly when the selected route bit is
clear. -/
namespace Alias29.U2752.Signer.Scan.OwnerPath
open HT3 (word)
set_option autoImplicit false

theorem bit_eq_zero_iff (r j : Nat) (hj : j < 64) :
    bit r j = 0 ↔ ((word r) >>> j).toNat % 2 = 0 := by
  have lt : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hj
  have key : (word r &&& word (2 ^ j)).toNat = (r % 2 ^ 64) &&& 2 ^ j := by
    rw [BitVec.toNat_and]
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have sh : ((word r) >>> j).toNat = (r % 2 ^ 64) >>> j := by
    rw [BitVec.toNat_ushiftRight]
    simp only [word, BitVec.toNat_ofNat]
  unfold bit
  have z : (0 : BitVec 64).toNat = 0 := rfl
  rw [← BitVec.toNat_inj, key, sh, z]
  have t : ((r % 2 ^ 64) >>> j).testBit 0 = (r % 2 ^ 64).testBit j := by
    simp
  rw [Nat.testBit_zero] at t
  generalize r % 2 ^ 64 = x at *
  have left : (x &&& 2 ^ j = 0) ↔ ¬ (x).testBit j = true := by
    constructor
    · intro h hb
      have := congrArg (fun n => n.testBit j) h
      simp [Nat.testBit_and, hb] at this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : j = i
      · subst hi
        simp [Nat.testBit_and, h]
      · simp [Nat.testBit_and, hi]
  have t2 : x.testBit j = true ↔ (x >>> j) % 2 = 1 := by
    constructor
    · intro h
      rw [h] at t
      exact of_decide_eq_true t
    · intro h
      rw [← t]
      exact decide_eq_true h
  rw [left, t2]
  omega

#print axioms bit_eq_zero_iff
end Alias29.U2752.Signer.Scan.OwnerPath
