import Uniform2754DrawPPrice
import Alias29Fund
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000

def cutoff (P : _root_.Alias29.U2754.DigestP.Point) : ℚ := ratio P * Moment.width
def meanCap (P : _root_.Alias29.U2754.DigestP.Point) (lin r : ℚ) :=
  max (base - cutoff P) (r*lin/10^6)
def pooled (cap heavy r : ℚ) := (cap*r + heavy*(r*r-r))/10^6

def available (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin : ℚ) (w : Row) (r : ℚ) :=
  pooled cap heavy r + shift (cutoff P) (meanCap P lin r) + Cap.F w * 2^127
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
