import Uniform2754ChainRadiusProofJointShiftLightDueMenus
import Uniform2754ChainWarmProofMenuPack
import Uniform2754ChainRadiusProofJointShiftFront
import Uniform2754ChainRadiusProofJointShiftBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000
set_option Elab.async false
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace DueWords
open Shift
def latePass (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then transfer L (fun n => cif (rateTicket4 q big A n)) else fun _ => 0

theorem lateOk (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Correct L (lateI4 q big A) (latePass L q big A) := by
  intro x w h
  unfold lateI4 latePass
  split
  · exact BatchMenu.advance _ h
  exact BatchMenu.empty L

variable (μ : ℕ)
def frontLayer (L q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  wordLayer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2) - μ * 2^(i.val+1))
    (program q d).early (program q d).fuel7 (earlyOp q big) (earlyPass L q big)
      one (earlySlots m d [0,1,2,3])

theorem layer (L q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :
    Rep L (stackFees4 μ q d m big) (frontLayer μ L q d m big) :=
  wordLayerOk _ _ _ _ _ (earlyOk L q big) (start L) _

def first (L q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :=
  let s := program q d
  let R := stamps s.first (stampOp q big d far)
  let V := fun i => transfer L (advanceCost q big (firstMenu d far i))
  let T := programWord R V (frontLayer μ L q d m big) s.depth 254 k
  if far then times precision (transfer L (advanceCost q big (anchor d)) T) else T

theorem firstOk (L q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Rep L (initialFees4 μ q d m big far k) (first μ L q d m big far k) := by
  have a := programOk (stamps (program q d).first (stampOp q big d far))
    (V:=fun i => push (advanceCost q big (firstMenu d far i)))
    (W:=fun i => transfer L (advanceCost q big (firstMenu d far i)))
    (fun i _ _ => BatchMenu.advance _) (layer μ L q d m big) (program q d).depth 254 k
  cases far
  · exact a
  exact BatchMenu.scaleBy precision (BatchMenu.advance _ a)

def front (L q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2) + μ * 2^(d.val+1)
  first μ L q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  first μ L q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem frontOk (L q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    Rep L (initialRows4 μ q d count m big) (front μ L q d count m big) :=
  add (firstOk μ L q d m big false _) (firstOk μ L q d m big true _)

def back (L q h : ℕ) (v : Mask) (big : Bool) :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := wordLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later4 q big) (latePass L q big) one (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      programWord (basket (ceilingDepth i) C (s.late i) (later4 q big))
        (fun n => latePass L q big (supportedAt (ceilingDepth i) C n))
        one s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem backOk (L q h : ℕ) (v : Mask) (big : Bool) :
    Rep L (finalRows4 q h v big) (back L q h v big) := by
  have T := wordLayerOk ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later4 q big) (lateOk L q big) (start L)
    (menuSlots (fun i => i ∈ v))
  unfold finalRows4 back
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact T
  | some i =>
    by_cases g : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos g]
      let C := catalogue i (ceilingDepth i)
      exact programOk (basket (ceilingDepth i) C ((program q 0).late i) (later4 q big))
        (V:=fun n => lateI4 q big (supportedAt (ceilingDepth i) C n))
        (W:=fun n => latePass L q big (supportedAt (ceilingDepth i) C n))
        (fun _ => lateOk L q big _) (start L) (program q 0).fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i h)
    simp only [if_neg g]
    exact T

#print axioms frontOk
#print axioms backOk

theorem frontRead (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) (n j : ℕ)
    (hj : j ≤ n) (fit : front μ n q d count m big n 1 < radix n) :
    initialRows4 μ q d count m big n 0 j = pull (front μ n q d count m big) n 0 j :=
  (read (frontOk μ n q d count m big) _ n 0 j le_rfl (Nat.zero_le _) hj fit).symm

theorem backRead (q h : ℕ) (m : Mask) (big : Bool) (n s j : ℕ)
    (hs : s ≤ n) (hj : j ≤ n) (fit : back n q h m big n 1 < radix n) :
    finalRows4 q h m big n s j = pull (back n q h m big) n s j :=
  (read (backOk n q h m big) _ n s j le_rfl hs hj fit).symm

#print axioms frontRead
#print axioms backRead

end DueWords
end BatchMenu
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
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
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 220000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




def shortPack (d : Fin 4) (m : Mask) :=
  ∀ μ : Fin 2,
    let w := BatchMenu.DueWords.front (1+μ.val) 2 4 d 2 m false
    w 2 1 < BatchMenu.radix 2 ∧ ∀ j : Fin 3, BatchMenu.pull w 2 0 j.val ≤ upF 1 2 j.val
def longPack (l : ℕ) (m : Mask) :=
  ∀ e : Fin 5,
    let w := BatchMenu.DueWords.back e.val 4 l m false
    w e.val 1 < BatchMenu.radix e.val ∧ ∀ a : Fin 3, ∀ j : Fin 5,
      a.val≤e.val → e.val≤2+a.val → j.val≤e.val →
      BatchMenu.pull w e.val a.val j.val ≤ rearHigh m.card a.val e.val j.val

theorem shortEq (d : Fin 4) (m : Mask) (ok : shortPack d m) : frontOK d m := by
  intro μ j
  rw [BatchMenu.DueWords.frontRead (1+μ.val) 4 d 2 m false 2 j.val (by omega) (ok μ).1]
  exact (ok μ).2 j

theorem longEq (l : ℕ) (m : Mask) (ok : longPack l m) (a : Fin 3) : rearOK l m a.val := by
  intro e j h0 h1 h2
  rw [BatchMenu.DueWords.backRead 4 l m false e.val a.val j.val h0 h2 (ok e).1]
  exact (ok e).2 a j h0 h1 h2
#print axioms shortEq
#print axioms longEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
