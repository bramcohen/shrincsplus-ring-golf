import Uniform2754Header
import Uniform2754DrawPScale
namespace Alias29.Header.Price.U2754P
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Finset
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 100000

def accTop (P : _root_.Alias29.U2754.DigestP.Point) : ℕ :=
  2826625351680 * 2^52 * 255^15 * 16773 * P.K
def accepted (P : _root_.Alias29.U2754.DigestP.Point) : ℚ := (accTop P : ℚ)/2^256
def factor0 (P : _root_.Alias29.U2754.DigestP.Point) : ℚ :=
  2^18*accTop P*251*10^12 /(2^129*29*2826571050756*250)
def billTop (P : _root_.Alias29.U2754.DigestP.Point) (r : Row) :=
  (column r 0 + column r 1 + column r 2)*2^18*accTop P*87*251*10^12
end
end Alias29.Header.Price.U2754P
