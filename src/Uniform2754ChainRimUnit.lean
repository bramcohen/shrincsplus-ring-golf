import Uniform2754ChainRimTariff
import Uniform2754ChainRimLabels
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
 {r : H → Choice} {b : H → Run}
open Wide.History2754.Witness.Repeated
variable (d : Fin 4) (root : (D ↪ H) → Option H) (score : (D ↪ H) → H → ℕ)
 (A B : Chart) (y : Named D A.D B.D r b) (u : ℕ) (g : H → Status) (j : H)
def earlyMenu : D ⊕ A.D → Bool → ℚ
 | .inl i => initialMenu d root score A B y (y.1 (.inl i)).val
 | .inr i => menu (A.menu i) earlyUnit
variable {d A B y g u j} {base : ↥(Assignment.common r b) → ℚ}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
