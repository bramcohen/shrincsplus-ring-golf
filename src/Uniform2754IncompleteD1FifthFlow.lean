import Uniform2754IncompleteD1FifthState

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def fifthFee (u q c : ℕ) :=
  let n := q-c
  if 1 < n then n * point u 5 1024 true * ((n-1) * point u 5 1023 true) else 0

theorem fifthTotal {r : Row} (lo : 4 < r.last) (hi : r.last < 8)
    (c i d n : ℕ) (hn : n ≤ r.lanes) :
    (jumpOut r c i).total r 4 true 5 d n = n * point r.width 5 d true := by
  simp [State.total,jumpOut,jumpGroup,fifthStart lo hi,hn,point]

theorem fifthExtraEq {r : Row} (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) (c i : ℕ) :
    fifthExtra p r f (jumpOut r c i) =
      (fifthFee r.width r.lanes c : ℚ) / 2^(i+96) * f (fifthWaiting c i) := by
  have slots : (jumpOut r c i).slots r true = r.lanes-c := rfl
  rw [fifthExtra,slots,fifthFee]
  split
  · rw [show (jumpOut r c i).center = i from rfl,reward,fifthPairTarget lo hi,amount,multiplier,if_neg (by rw [fifthOpen lo]; decide),
      mul_one]
    apply congrArg (· * f (fifthWaiting c i))
    simp only [fifthPair,slots,fifthTotal lo hi c i _ (r.lanes-c) (by omega),
      fifthTotal lo hi c i _ (r.lanes-c-1) (by omega),Nat.cast_mul]
    change (↑(4:ℕ) : ℚ) * _ * _ / 2^(i+2+96) = _
    rw [show i+2+96 = i+96+2 by omega,pow_add _ (i+96) 2]
    norm_num
    ring
  simp

theorem fifthIdleEq {r : Row} (lo : 4 < r.last) (hi : r.last < 8)
    (p : Price) (f : State → ℚ) (c i j : ℕ) :
    fifthIdle p r f (jumpOut r c i) j =
      if i = 0 then 0 else f (quietState c j (quietBit 4 i 0 j) []) / 2^i := by
  rw [fifthIdle,show (jumpOut r c i).center = i from rfl]
  split
  · rfl
  rename_i h
  rw [reward,fifthIdleTarget lo hi c i j (Nat.pos_of_ne_zero h),
    amount,multiplier,if_neg (by rw [fifthOpen lo]; decide),mul_one]
  change (↑(4:ℕ) : ℚ) / 2^(i+2) * _ = _
  rw [pow_add]
  norm_num
  ring

#print axioms fifthExtraEq
#print axioms fifthIdleEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
