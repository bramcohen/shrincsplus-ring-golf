import Uniform2754RimArithmeticEndData
import Mathlib.Tactic.Eval
import Uniform2754HighSourceRollingSparseBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
namespace ExactTrial
private def endpoints (top : Bool) : Ledger :=
  sparseReceipt.mapIdx fun c row => row.mapIdx fun h u =>
    if c == 1 && h == 0 then (if top then 272861 else 3071728980000000)
    else (if top then u else 2^128) / Nat.gcd u (2^128)

def endpointNums : Ledger := eval% endpoints true
def endpointDens : Ledger := eval% endpoints false

theorem sameNums : endpointNums = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.endpointNums := rfl
theorem sameDens : endpointDens = _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.endpointDens := rfl
#print axioms sameNums
#print axioms sameDens
end ExactTrial
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
