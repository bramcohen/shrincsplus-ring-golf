import RetainListedRear2752
import Uniform2754LightShiftWords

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

namespace BatchMenu
def listedStream (L q h : ℕ) (v : Mask) (big : Bool) :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := wordLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (latePass L q big) one (memberSlots v)
  match firstMember v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      programWord (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => latePass L q big (supportedAt (ceilingDepth i) C n))
        one s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem listedStream_eq (L q h : ℕ) (v : Mask) (big : Bool) :
    back L q h v big = listedStream L q h v big := by
  unfold back listedStream
  simp only [memberSlots_eq, firstMember_eq]
  <;> cases firstMember v [0,1,2,3] <;> rfl

def listedShiftStream (L q h : ℕ) (v : Mask) (big : Bool) :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := wordLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later4 q big) (ShiftWords.latePass L q big) one (memberSlots v)
  match firstMember v [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      programWord (basket (ceilingDepth i) C (s.late i) (later4 q big))
        (fun n => ShiftWords.latePass L q big (supportedAt (ceilingDepth i) C n))
        one s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem listedShiftStream_eq (L q h : ℕ) (v : Mask) (big : Bool) :
    ShiftWords.back L q h v big = listedShiftStream L q h v big := by
  unfold ShiftWords.back listedShiftStream
  simp only [memberSlots_eq, firstMember_eq]
  <;> cases firstMember v [0,1,2,3] <;> rfl

end BatchMenu
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
open PhysicalSum.ChainRim.PackedRow.MenuDP
open RetainPacked2752.PriceCache (Rear readRear)
noncomputable section

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu

def ticketCheck (w : BatchMenu.Stream) (n a i : ℕ) :=
  (decide (a ≤ n ∧ i ≤ n ∧ w n 1 < BatchMenu.radix n), BatchMenu.pull w n a i)

theorem ticketCheck_eq {n a i x : ℕ} {w : BatchMenu.Stream}
    {Y : PhysicalSum.ChainRim.PackedRow.MenuDP.Tickets}
    (hw : Rep n Y w) (ok : ticketCheck w n a i = (true,x)) : Y n a i = x := by
  have test := congrArg Prod.fst ok
  have cost := congrArg Prod.snd ok
  change decide (a ≤ n ∧ i ≤ n ∧ w n 1 < BatchMenu.radix n) = true at test
  obtain ⟨ha,hi,hfit⟩ := of_decide_eq_true test
  exact (BatchMenu.read hw _ n a i le_rfl ha hi hfit).symm.trans cost

def rearWord (q : ℕ) : Rear → Bool × ℕ
  | (r,h,v,big,a,n,i) =>
    ticketCheck (if r = 0 then listedStream n q h (LightMaskList.maskOf v) big
      else listedShiftStream n q h (LightMaskList.maskOf v) big) n a i

theorem rearWord_eq (q : ℕ) (k : Rear) (x : ℕ)
    (ok : rearWord q k = (true,x)) : readRear (tables q) k = x := by
  rcases k with ⟨r,h,v,big,a,n,i⟩
  simp only [rearWord, readRear, tables] at ok ⊢
  by_cases hr : r = 0
  · rw [if_pos hr, ← listedStream_eq] at ok
    rw [if_pos hr]
    exact ticketCheck_eq (BatchMenu.backOk n q h (LightMaskList.maskOf v) big) ok
  · rw [if_neg hr, ← listedShiftStream_eq] at ok
    rw [if_neg hr]
    exact ticketCheck_eq (ShiftWords.backOk n q h (LightMaskList.maskOf v) big) ok

theorem validRearWords (q : ℕ) (xs : List (Rear × ℕ))
    (ok : xs.map (fun p => rearWord q p.1) = xs.map (fun p => (true,p.2))) :
    RetainPacked2752.PriceCache.Valid (readRear (tables q)) xs := by
  unfold RetainPacked2752.PriceCache.Valid
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.cons.injEq] at ok
    rw [List.map_cons, rearWord_eq q p.1 p.2 ok.1, ih ok.2]


end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Terminal
