import TinyPlan
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 2000
attribute [local irreducible] edge Joint.read wire lowPos lastBit
def hot (p a b : ℕ) : Prop :=
 (p=0 ∧ a=1 ∧ b=0) ∨ (p=2048 ∧ a=0 ∧ b=1)
instance (p a b : ℕ) : Decidable (hot p a b) := by unfold hot;infer_instance
end
end Short2755.Primary.Trio.Track.Price
