import Uniform2754OrdinaryHistoryProbePickFuture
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
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
    {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
    {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}

variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
    {g : H → Status} {M A N : H → ℚ}



open Assignment
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
theorem untouched (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b) :
    j ∉ firstOwners r b y ∧ j ∉ univ.image (Assignment.front r b y).2 ∧
    j ∉ univ.image (back r b y) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inl i)).property)
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact outside (commonSub r b (y.1 (.inr i)).property)
  intro h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact outside (acceptsLate r b y i)

theorem centerBox (y : Named D E G r b) (j : H) (outside : j ∉ eligibleLate b)
    (root : Option H) (score : H → ℕ) (i : E → Wide.Ticket) (t : G → Wide.Ticket) :
    Wide.pairBox p (poolAt p w d Z root (firstOwners r b y) score) w
      (Assignment.both r b y i t) j = Z j := by
  obtain ⟨a,u,v⟩ := untouched y j outside
  have base : poolAt p w d Z root (firstOwners r b y) score j = Z j := if_neg a
  ext x
  rw [Wide.pairBox,mem_filter,base]
  simp [Assignment.both,remote _ _ _ u,remote _ _ _ v]

#print axioms centerBox
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
