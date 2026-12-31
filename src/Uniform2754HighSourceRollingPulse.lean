import Uniform2754HighSourceRollingEndpoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Signed
noncomputable section
set_option maxHeartbeats 2600000
def get : List ℕ → ℕ → ℕ
 | [],_ => 0
 | x::_,0 => x
 | _::xs,n+1 => get xs n
def lift (x : List ℕ) (i : ℕ) : ℚ := (get x i : ℚ)*256^i/2^128
def perRole (x : List ℕ) (i : ℕ) := lift x i/i.factorial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
