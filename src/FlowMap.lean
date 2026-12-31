import DualRows
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
structure Row (A : Type) where
 support : Finset A
 amount : A → ℕ
variable {A B E : Type} (s : ℕ) (b : Bool) (r : Row A)
end
end Short2755.Primary.Trio.Track.Block.Flow
