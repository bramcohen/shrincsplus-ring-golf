import Uniform2752HeaderPFacts
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754HeaderPInstance`.  The 2,754 file proves `facts0 : Facts P0` for the reference point
(K = 4379) from the fixed 2,754 modules (`Draw2754.eq_cap`, `Draw2754.header_forecast`, `U2754.aggregate`,
`U2754.charge`, `decide +kernel` for 543).  Those theorems ARE the 2,754 header sheet (bounds 157892, 543, 157349,
157263/10^12; draw scale 4379/4002), so they cannot be restated for 2,752 without its numbers.  The 2,752 route takes the
reference facts as the hypothesis `Reference` (a point `P0`, its bounds `c`, and `Facts P0 P0 c`); the 2,754 proof of
that hypothesis stays in `Uniform2754HeaderPInstance` and can be reused verbatim if the 2,752 reference point is the
2,754 one. -/
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Short2755.Primary.RootGame.Alias29.Draw2754P.Instance2752 (rel rel_self)

structure Reference where
  P0 : _root_.Alias29.U2754.DigestP.Point
  c : Consts
  facts0 : Facts P0 P0 c

theorem Reference.scale_inst (R : Reference) : rel R.P0 R.P0 = 1 := rel_self R.P0

end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP2752
