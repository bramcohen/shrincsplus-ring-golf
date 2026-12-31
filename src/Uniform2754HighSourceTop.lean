import Alias29ContactsPairPermute
import Alias29Alphabet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset _root_.Alias29.Alphabet
set_option maxHeartbeats 5000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 50000
def noncentral (u t : ℕ) : ℚ :=
 let l := 2^t
 if 1024 < u*l then
  (2048:ℚ) * (((u*l+2048)/2049-l/2049 : ℕ) : ℚ) / ((l*(u-1) : ℕ) : ℚ)
 else 0
def degreeScale (k t : ℕ) := max 1 (noncentral (16*2^k) (max t 11))
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
