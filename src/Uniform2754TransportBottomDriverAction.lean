import Uniform2754TransportBottomDriverMissing
import Uniform2754TransportBottomDriverProbe
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (E : K × Coord → Finset Label)
 (released : K × Coord → Bool)
structure Action (D : Type) where
 view : (D → Label) → (D → Bool) × ℕ
 respects : ∀ x i, (view x).1 i = false → ∀ y, (∀ j, j ≠ i → x j = y j) → view y = view x
namespace Action
variable (d : K × Coord) (act : Action (K × Coord))
variable [Fintype K] [DecidableEq K] (a : K → Accepted) (u : Setup K S)
 (x : K × Coord → Label)
end Action
end
end Uniform2754.Menu.Transport.QueueSite.Layout
