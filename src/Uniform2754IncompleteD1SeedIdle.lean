import Uniform2754IncompleteD1SeedSplit
import Uniform2754IncompleteD1FifthFlow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

theorem seedIdleTerm {r : Row} {b w : ℕ} (ok : seedFits r b = true)
    (hq : r.lanes ≤ 28) (pad : b+58 ≤ w) (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) (c k j : ℕ) (hk : k ≤ r.lanes) :
    (digit w c (slotSeed r w k) : ℚ) *
      ((k.choose j : ℚ) * fifthIdle p r f (jumpOut r c k) j) =
      (↑(k.choose j * digit w c (seedLive r w k)) : ℚ) *
        f (quietState c j (quietBit 4 k 0 j) []) / 2^28 := by
  rw [fifthIdleEq lo hi,seedLive]
  split
  · simp
  rw [(seedShiftRead ok (by omega : b+28 ≤ w) k hk).2,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  have pow : (2:ℚ)^28 = 2^(28-k)*2^k := by
    rw [←pow_add,Nat.sub_add_cancel (by omega : k ≤ 28)]
  rw [pow]
  field_simp

#print axioms seedIdleTerm
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
