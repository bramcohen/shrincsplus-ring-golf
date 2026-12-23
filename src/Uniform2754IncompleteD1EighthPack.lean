import Uniform2754IncompleteD1LaneFold
import Uniform2754IncompleteD1ClassUnit
import Uniform2754IncompleteD1EighthCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def eighthPoint (r : Row) (s : State) :=
  (if s.pending then (if rebate r 8 s then 5 else 18) else 4) *
    maskRate 8 8 true s.center .old s.marks * 2^(34-s.center)

def eighthLast (r : Row) (w : ℕ) (s : State) :=
  eighthPoint r s * (1 <<< (endLevel s*w))

def eighthPack (r : Row) (w : ℕ) :=
  laneFold r 5 w (laneFold r 6 w (laneFold r 7 w (eighthLast r w)))

theorem eighthLastEq (r : Row) (w : ℕ) :
    LaneValue w (eighthLast r w) (eighthLast r 0) (eighthEnd r) := by
  intro s
  change ClassLanes w (eighthLast r w s) (eighthLast r 0 s) (fun z a => eighthEnd r z s a)
  have h := lanesScale (lanesUnit w (endLevel s) (Nat.lt_succ_of_le (endLevelCap s))) (eighthPoint r s)
  simpa only [eighthLast,eighthPoint,eighthEnd,mul_ite,mul_zero,mul_one,
    Nat.mul_zero,Nat.shiftLeft_zero] using h

theorem eighthPackEq (r : Row) (w : ℕ) :
    LaneValue w (eighthPack r w) (eighthPack r 0) (eighthKernel r) :=
  laneFoldEq (laneFoldEq (laneFoldEq (eighthLastEq r w) r 7) r 6) r 5

#print axioms eighthPackEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
