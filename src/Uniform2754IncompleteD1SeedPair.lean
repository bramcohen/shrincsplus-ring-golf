import Uniform2754IncompleteD1SeedShift
import Uniform2754IncompleteD1FifthFlow
import Uniform2754IncompleteD1FreshMask

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit scaleLane)
open _root_.Uniform2754.D1.Fresh (fastFresh fastFreshEq freshBelow freshRead)
set_option Elab.async false

def seedPairRate (u : ℕ) := point u 5 1024 true * point u 5 1023 true

theorem seedPairFee (u q c : ℕ) :
    fifthFee u q c = seedPairRate u * (q-c).descFactorial 2 := by
  rw [fifthFee,seedPairRate]
  split
  · rw [Nat.descFactorial_succ,Nat.descFactorial_one]
    ac_rfl
  next h =>
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : q-c < 2),mul_zero]

def seedPair (r : Row) (w k : ℕ) :=
  seedPairRate r.width * fastFresh w (r.lanes+1) 1 2 (seedShift r w k)

theorem seedPairRead {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b+124 ≤ w)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (k c : ℕ) (hk : k ≤ r.lanes) (hc : c ≤ r.lanes) :
    digit w c (seedPair r w k) =
      if 2 ≤ c then seedPairRate r.width * (2^(28-k) * digit w (c-2) (slotSeed r w k)) else 0 := by
  have bound : seedPairRate r.width ≤ 2^96 := by
    rcases hu with e|e|e <;> rw [e] <;> decide +kernel
  have sh := seedShiftRead ok (by omega : b+28 ≤ w) k hk
  rw [seedPair,fastFreshEq]
  have cap (i : ℕ) : seedPairRate r.width *
      digit w i (Uniform2754.D1.Fresh.freshShift w (r.lanes+1) 1 2 (seedShift r w k)) < 2^w := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) ?_
    refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (freshBelow sh.1 i) (by positivity)) ?_
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [scaleLane cap]
  have eq := freshRead (by omega : 0 < w) (by decide : 0 < 1) (Nat.lt_succ_of_le hc) 2 (seedShift r w k)
  simp only [zero_mul,zero_add] at eq
  rw [eq]
  split
  · rw [sh.2]
  rw [mul_zero]

#print axioms seedPairRead
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
