import Uniform2754OrdinaryHistoryProbeLocalRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
structure Separable (F : Ticket → ℚ) where
 row : Ticket → (i : Fin 11) → Fin (radix i.val) → ℚ
 split : ∀ a u,F (reticket a u) = ∏ i,row a i (u i)
namespace Separable
variable {F G : Ticket → ℚ} (L : Separable F) (M : Separable G)
variable (k : Fin 3) (j : ℕ) (r : Ticket)
end Separable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
