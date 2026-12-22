import Uniform2754LightScreenRenew
import Alias29ColumnLocalAvg

/-! UNTESTED. The law of the new starts is the salt supply of `assess`.

`config g` is `params (2^26) g.acc g.dist g.oth`, whose start law is `$ᵗ Salt` (the field `r0Dist`), and `SaltDraw` is `$ᵗ Salt`; `startTable Message` and `saltSupply g` are both the
table `tab (fun _ => $ᵗ Salt)` over the messages. So the two laws are equal, for every game `g` (`startTable_eq_saltSupply`), and averages over them agree
(`startTable_EV_eq_saltSupply`). The start law does not depend on `g`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. The start law of the salted experiments is the salt supply of `assess`, for every game. -/
theorem startTable_eq_saltSupply (g : Game Answer) :
    startTable Message = saltSupply g := rfl

/-- UNTESTED. Averages over the two laws agree. -/
theorem startTable_EV_eq_saltSupply (g : Game Answer) (F : Starts → ℝ≥0∞) :
    expectedValue (startTable Message) F = expectedValue (saltSupply g) F := by
  rw [startTable_eq_saltSupply g]

#print axioms startTable_eq_saltSupply
end
end Short2755.Primary.RootGame.Alias29.External.Projection
