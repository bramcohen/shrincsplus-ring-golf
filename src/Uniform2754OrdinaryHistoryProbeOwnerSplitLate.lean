import Uniform2754OrdinaryHistoryProbeOwnerCensus
import Uniform2754OrdinaryHistoryProbeSignedMix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Assignment
variable {D G N W : Type} [DecidableEq G] [Fintype G]
abbrev Full (D G N W : Type) := (D ↪ N) × (G ↪ N ⊕ W)
abbrev Side (D N W : Type) (B : Finset G) := Owners D (↥(Bᶜ)) (↥B) N W
def pack (B : Finset G) (x : Side D N W B) : Full D G N W :=
 (x.1,⟨fun i => if h : i ∈ B then Sum.inr (x.2.2 ⟨i,h⟩)
   else Sum.inl (x.2.1 ⟨i,mem_compl.mpr h⟩),by
     intro i j he
     dsimp only at he
     split at he <;> split at he
     · exact congrArg Subtype.val (x.2.2.injective (Sum.inr.inj he))
     · contradiction
     · contradiction
     exact congrArg Subtype.val (x.2.1.injective (Sum.inl.inj he))⟩)
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
