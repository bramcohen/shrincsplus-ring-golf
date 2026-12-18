import Uniform2754OrdinaryHistoryProbePickBestOrder
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalRanks Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool (futurePath through36)
variable {H : Type} [Fintype H] [DecidableEq H]

open Wide.History2754.Witness.Discount Ordinary2754.Second Full2754.Positive

open Pool (BatchData)
open Paired.History2754Arrival

open Pool.BatchData
def netPlain (u : ℕ) (d : Fin 4) (g : H → Status) (r : H → Choice) (b : H → Run) :
    Board H := fun _ t A B => best (D:=t.D) d (fun _ => none)
      (fun v => t.apply v (fun _ => 0)) A B u g r b

def netShift (u : ℕ) (d : Fin 4) (g : H → Status) (r : H → Choice) (b : H → Run) :
    Board H := fun _ t A B => best (D:=Unit ⊕ t.D) d (fun v => some ((Assignment.separate v).1 ()))
      (fun v => t.apply (Assignment.separate v).2 (fun _ => 0)) A B u g r b

def netComputed (choose : Guide) : Costs :=
  fun k n d m g r b => max 0 (figure (r:=r) (b:=b) d n (Ordinary2754.cap n) m
    (choose k n d m g r b) (netPlain (Event.width k) d g r b) (netShift (Event.width k) d g r b))

theorem netComputedLedger (choose : Guide) : NetLedger (netComputed choose) := by
  intro k n _ _ d
  refine ⟨fun _ _ _ _ => le_max_left ..,?_⟩
  intro m g r b _ _ _ _ _
  refine ⟨choose k n d m g r b,netPlain (Event.width k) d g r b,
    netShift (Event.width k) d g r b,⟨?_,?_⟩,le_max_right ..⟩
  · intro x t A B _
    exact (bestIff _ _ _ _ _ _ _ _ _ _).mpr le_rfl
  intro x t A B _
  exact (bestIff _ _ _ _ _ _ _ _ _ _).mpr le_rfl

theorem numerical26 (choose : Guide) {x : ℚ}
    (receipt : tableCost (posted (netComputed choose) 26) ≤ x/10^6) :
    tableCost actualFour ≤ (x+123/1000)/10^6 :=
  net26 _ (netComputedLedger choose) receipt

#print axioms numerical26
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
