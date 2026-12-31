import Uniform2754OrdinaryHistoryProbePickWords
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]
variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
def separate (v : (D ⊕ E) ↪ H) : Σ _ : D ↪ H,E ↪ H :=
 ⟨⟨fun i => v (.inl i),fun _ _ e => Sum.inl.inj (v.injective e)⟩,
  ⟨fun i => v (.inr i),fun _ _ e => Sum.inr.inj (v.injective e)⟩⟩
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
