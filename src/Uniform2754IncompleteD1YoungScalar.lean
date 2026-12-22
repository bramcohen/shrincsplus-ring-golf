import Uniform2754IncompleteD1YoungEnd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem classPush (q c a : ℕ) (z : ℕ × ℕ) :
    ((q-c).descFactorial a : ℚ) * classDraw q (c+a) z =
      classDraw q c z * (if a ≤ z.1-c then 1 else 0) := by
  unfold classDraw
  split
  · exact drawPush _ _ _ _
  simp

theorem youngScalar (q c a w d D n : ℕ) (z : ℕ × ℕ) (hd : d ≤ 132) :
    ((q-c).descFactorial a : ℚ) *
        (w / (2:ℚ)^d * (classDraw q (c+a) z / 2^D * n)) =
      classDraw q c z / 2^(132+D) *
        ((if a ≤ z.1-c then w * 2^(132-d) * n else 0 : ℕ) : ℚ) := by
  rw [show ((q-c).descFactorial a : ℚ) *
      (w / (2:ℚ)^d * (classDraw q (c+a) z / 2^D * n)) =
      ((q-c).descFactorial a : ℚ) * classDraw q (c+a) z *
        (w / 2^d / 2^D * n) by ring,classPush]
  by_cases h : a ≤ z.1-c
  · rw [if_pos h,if_pos h,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      pow_add,show (2:ℚ)^132 = 2^(132-d)*2^d by rw [←pow_add,Nat.sub_add_cancel hd]]
    field_simp
  simp [h]

#print axioms youngScalar
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
