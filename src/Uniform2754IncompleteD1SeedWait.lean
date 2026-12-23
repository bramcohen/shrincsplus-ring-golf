import Uniform2754IncompleteD1SeedPair

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def seedWaitPay (r : Row) (w c k : ℕ) (f : State → ℚ) :=
  if c+2 ≤ r.lanes then
    (digit w (c+2) (seedPair r w k) : ℚ) / (r.lanes-(c+2)).factorial /
      2^124 * f (fifthWaiting c k)
  else 0

theorem seedWaitEq {r : Row} {b w : ℕ} (ok : seedFits r b = true) (pad : b+124 ≤ w)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (hq : r.lanes ≤ 28) (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) (c k : ℕ) (hk : k ≤ r.lanes) :
    (digit w c (slotSeed r w k) : ℚ) / (r.lanes-c).factorial *
      fifthExtra p r f (jumpOut r c k) = seedWaitPay r w c k f := by
  rw [fifthExtraEq lo hi,seedWaitPay,seedPairFee]
  split
  next fits =>
    rw [seedPairRead ok pad hu k _ hk fits,if_pos (by omega),Nat.add_sub_cancel,
      Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have fac : ((r.lanes-c).factorial : ℚ) =
        ((r.lanes-(c+2)).factorial : ℚ) * (r.lanes-c).descFactorial 2 := by
      rw [←Nat.cast_mul,←Nat.sub_sub,Nat.factorial_mul_descFactorial (by omega : 2 ≤ r.lanes-c)]
    have power : (2:ℚ)^124 = 2^(28-k)*2^(k+96) := by
      rw [←pow_add,show 28-k+(k+96)=124 by omega]
    have nz : ((r.lanes-c).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have nz' : ((r.lanes-(c+2)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [power]
    field_simp
    rw [fac]
    ring
  next off =>
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : r.lanes-c < 2)]
    simp

#print axioms seedWaitEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
