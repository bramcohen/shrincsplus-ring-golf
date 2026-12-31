import FlowLocal
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
structure Middle where
 k : ℕ
 r : ℕ
 x : ℕ
 y : ℕ
 h : ℕ
 deriving DecidableEq
variable (c : Table) (q : ℕ) (b : Bool)
end
end Short2755.Primary.Trio.Track.Block.Flow
