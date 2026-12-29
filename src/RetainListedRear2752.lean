import RetainPriceCache2752
import RetainTableInputs2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
namespace MenuDP
open Shift

def firstMember (v : Mask) : List (Fin 4) → Option (Fin 4)
  | [] => none
  | d::ds => if d ∈ v then some d else firstMember v ds

theorem firstMember_eq (v : Mask) (xs : List (Fin 4)) :
    Wide.History2754.firstLoss (fun i => i ∈ v) xs = firstMember v xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d ∈ v <;> simp [Wide.History2754.firstLoss, firstMember, h, ih]

def memberSlots (v : Mask) :=
  ([0,1,2,3] : List (Fin 4)).filter (fun i => decide (i ∈ v))

theorem memberSlots_eq (v : Mask) :
    menuSlots (fun i => i ∈ v) = memberSlots v := by
  unfold menuSlots memberSlots
  apply congrArg (fun f => ([0,1,2,3] : List (Fin 4)).filter f)
  funext i
  by_cases h : i ∈ v <;> simp [h]

def listedRows (q h : ℕ) (v : Mask) (big : Bool) : Tickets :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := iLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (lateI q big) oneTicket (memberSlots v)
  match firstMember v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      cook (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        oneTicket s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem listedRows_eq (q h : ℕ) (v : Mask) (big : Bool) :
    finalRows q h v big = listedRows q h v big := by
  unfold finalRows listedRows
  simp only [memberSlots_eq, firstMember_eq]
  <;> cases firstMember v [0,1,2,3] <;> rfl

def listedRows4 (q h : ℕ) (v : Mask) (big : Bool) : Tickets :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := iLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later4 q big) (lateI4 q big) oneTicket (memberSlots v)
  match firstMember v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      cook (basket (ceilingDepth i) C (s.late i) (later4 q big))
        (fun n => lateI4 q big (supportedAt (ceilingDepth i) C n))
        oneTicket s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem listedRows4_eq (q h : ℕ) (v : Mask) (big : Bool) :
    finalRows4 q h v big = listedRows4 q h v big := by
  unfold finalRows4 listedRows4
  simp only [memberSlots_eq, firstMember_eq]
  <;> cases firstMember v [0,1,2,3] <;> rfl

end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open PhysicalSum.ChainRim.PackedRow.MenuDP
open RetainPacked2752.PriceCache (Rear readRear)
noncomputable section

def listedRear (q : ℕ) : Rear → ℕ
  | (r,h,v,big,a,e,i) =>
    if r=0 then listedRows q h (LightMaskList.maskOf v) big e a i
    else listedRows4 q h (LightMaskList.maskOf v) big e a i

theorem readRear_eq (q : ℕ) : readRear (tables q) = listedRear q := by
  funext x
  rcases x with ⟨r,h,v,big,a,e,i⟩
  simp only [readRear, tables, listedRear, listedRows_eq, listedRows4_eq]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
