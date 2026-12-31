import DualRows
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
structure Table where
 scale : ℕ
 positive : 0 < scale
 start : Bool → ℕ → ℕ
 link : Bool → ℕ → State → ℕ → ℕ
 shift : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
 finish : Bool → ℕ → ℕ → ℕ
variable (c : Table)
variable (q : ℕ) (seven : Bool) (w : Kernel) (f : ℕ → Curve)
end
end Short2755.Primary.Trio.Track.Block.Flow
