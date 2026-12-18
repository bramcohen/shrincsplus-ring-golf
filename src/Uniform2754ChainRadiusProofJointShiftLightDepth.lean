import Uniform2754ChainRadiusProofJointShiftLightFloor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000


open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open Wide.History2754.Draws
namespace WideFinal


open PhysicalSum.ChainRim

theorem earlyRaises (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : raises (earlyI q big C) := by
  unfold earlyI
  split
  · exact pushRaises _
  · exact zeroRaises

theorem lateRaises (q : ℕ) (big : Bool) (C : Finset Wide.Ticket) : raises (lateI q big C) := by
  unfold lateI
  split
  · exact pushRaises _
  · exact zeroRaises

def slotReaches (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (i : Fin 4) :=
  let C := catalogue i (J i)
  reaches (basket (J i) C (rule i) M) n (Draws.ceiling (J i) C) (due i) 1

theorem layerDepth (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → NOp) (l : List (Fin 4))
    (e : ∀ a,raises (V a)) (ok : ∀ i,slotReaches J due rule n M i=true) :
    emptyBelow l.length (iLayer J due rule n M V oneTicket l) := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons i l ih =>
    let C := catalogue i (J i)
    exact cookFloor (basket (J i) C (rule i) M)
      (fun h => V (supportedAt (J i) C h))
      (fun _ => e _) ih n (Draws.ceiling (J i) C) (due i) 1 (ok i)

def rearCheck (q : ℕ) (big : Bool) (i : Fin 4) :=
  slotReaches ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) i

theorem rearComplete (q h : ℕ) (big : Bool) (ok : ∀ i,rearCheck q big i=true) :
    emptyBelow 4 (finalRows q h univ big) := by
  have cert := layerDepth ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) _ [0,1,2,3] (lateRaises q big) ok
  unfold finalRows
  dsimp only
  have f : Wide.History2754.firstLoss (fun i => i ∈ (univ : Mask)) [0,1,2,3] = some 0 := by
    simp [Wide.History2754.firstLoss]
  simp only [f,show ¬ (2 ≤ (0:Fin 4).val ∧ (∀ j, j ∈ (univ : Mask) → j=0)) from by simp,if_false]
  simpa [MenuDP.menuSlots] using cert

#print axioms rearComplete
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
