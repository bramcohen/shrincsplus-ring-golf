import Uniform2754OrdinaryHistoryProbePickAdjAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling

open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired
open Reentry.Partial.Flex.Wide.History2754
variable {H : Type} [Fintype H] [DecidableEq H]
open Assignment PhysicalSum
namespace BatchData
variable (d : Fin 4)

open Wide.History2754.Witness.Discount (Selection)
open Wide.History2754.Draws
variable (Q z : ℕ) (m : Paired.Mask) (s : Selection)

open Signed

variable {D : Type} [Fintype D] [DecidableEq D] (root : (D ↪ H) → Option H)
    (score : (D ↪ H) → H → ℕ) (early late : Chart)


variable (u : ℕ) (g : H → Status) (r : H → Choice) (b : H → Run)


abbrev namedRows (D : Type) (early late : Chart) (r : H → Choice) (b : H → Run) :=
  Named D early.D late.D r b

def feesAt (order : namedRows D early late r b → bookings g r b)
    (y : namedRows D early late r b) (i : Fin (Fintype.card (darkLabels g r b))) :=
  unitFee d root score early late y u g
    ((Fintype.equivFin (darkLabels g r b)).symm (order y i)).val

theorem adjTerminal (size : Fintype.card H ≤ 28)
    (order : namedRows D early late r b → bookings g r b)
    (P : Finset late.D → ℕ → ℚ)
    (limit : ∀ B : Finset late.D,∀ r0 ∈ range (Fintype.card (D ⊕ early.D)+1),
      feasible (Fintype.card (D ⊕ early.D)) (Fintype.card late.D) B.card
        (Assignment.common r b).card (Assignment.extra r b).card r0 →
      PanelProof (Fintype.card H) (Fintype.card {j : H // active g r b j})
        (feesAt d root score early late u g r b order) B r0 (P B r0)) :
    best d root score early late u g r b ≤ ∑ i ∈ range 4,
      postedPart (Fintype.card (D ⊕ early.D)) (Fintype.card late.D)
        (Assignment.common r b).card (Assignment.extra r b).card P i := by
  apply (bestIff d root score early late u g r b _).mp
  refine ⟨order,?_⟩
  have small : Fintype.card (darkLabels g r b) ≤ Fintype.card H :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have t := adjAll small size (Fintype.card {j : H // active g r b j})
    (feesAt d root score early late u g r b order) P
    (fun B r0 hr h => limit B r0 hr (by simpa only [Fintype.card_coe] using h))
  simp only [Fintype.card_coe] at t
  exact t

#print axioms adjTerminal
end BatchData
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
