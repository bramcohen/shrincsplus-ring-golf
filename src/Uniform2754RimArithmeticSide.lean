import Uniform2754RimArithmeticDoubleStep
import Uniform2754RimArithmeticDefSide
import Uniform2754RimArithmeticEndCuts
import Uniform2754RimArithmeticScaleStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000

def side (i : ℕ) := laterSide[i]?.getD 0

theorem side_checked : (List.range 78).all
    (fun c => decide (sideStep centerPacked sideOne 56 g0 g1 c = side c)) = true := by
  decide +kernel

theorem side_eq {z : Cut} (red : sideReduces z) (i : ℕ) (hi : i ≤ 77) :
    side i = later z i 1 := by
  have e : sideStep centerPacked sideOne 56 g0 g1 i = side i :=
    of_decide_eq_true (List.all_eq_true.mp side_checked i (List.mem_range.mpr (by omega)))
  rw [← e,later_side red]
  apply side_congr
  · exact fun j => sidePacked_eq i j (by omega)
  · exact fun j => sideOne_pool i j hi
  · exact fun j _ => (centerGuard_eq j (by omega)).symm
  · exact fun j _ => (oneGuard_eq j (by omega)).symm

#print axioms side_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
