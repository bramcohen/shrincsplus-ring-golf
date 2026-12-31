import Alias29Cube
import Alias29FastCDF
import Alias29PackedRank
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.Transform _root_.Alias29.CDF _root_.Alias29.Radix
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
def gridValue (b : ℕ) (f : ℕ → ℕ) (prodAt : Quad → ℕ) :=
 cube (cap b + 1) 4 fun t =>
  _root_.Alias29.Transform.diff 4 (cap b + 1) (fun y => f (countAt (packed b) y)) t *
   (prodAt t : ℤ)
variable {H A : Type} [Fintype H] [DecidableEq H] [Fintype A]
variable (d : H → A → Draw) (w : Path) (b : ℕ) (wt : H → A → ℕ) (f : ℕ → ℕ)
end Short2755.Primary.RootGame.Alias29.Paths
