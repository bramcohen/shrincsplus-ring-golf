import Uniform2754ChainRadiusProofJointShiftLightQuoteTest
import Uniform2754ChainWarmProofFourPrice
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
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool



def fourGroup (D y a f g : ℕ) := sumTo (fun r => upperCell D y a r f g) 5

theorem fourGroupLe (d : Fin 4) (b lim : ℕ) (m v : Mask) (D y a : ℕ)
    (first : m ∈ Bands.first d) (small : lim ≤ 2) (budget : D+a ≤ 4) :
    integerGroup 4 d b lim m v D y a ≤ fourGroup D y a m.card v.card := by
  unfold integerGroup fourGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=4-b) (lim:=lim) budget (by omega)
      (frontMenu d m first) (fun _ => backMenu v lim small)
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r hr => sum_eq_zero fun x hx => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk hr hx
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < D-x+a+r by omega]
  rfl

def fourRow (z : Cell) (f g D k : ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    let x := fourGroup D j a f g
    if x=0 then 0 else
      x * (D.factorial * z.ctx.extra.descFactorial a) *
        sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
        2048^(4*4-(D+a+tailSleep z D k a))) 5) (z.ctx.extra+1)

theorem fourRowLe (z : Cell) (d : Fin 4) (b : ℕ) (m v : Mask) (D k : ℕ)
    (first : m ∈ Bands.first d) (small : z.limit ≤ 2) (budget : D+z.ctx.extra ≤ 4) :
    directRow z 4 d b m v D k ≤ fourRow z m.card v.card D k := by
  simp only [directRow,fourRow,sumTo_eq,dotDigit]
  refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
  rw [mem_range] at ha
  have h := fourGroupLe d b z.limit m v D j a first small (by omega)
  split
  · next e => rw [e] at h; simp [Nat.eq_zero_of_le_zero h]
  iterate 3 apply Nat.mul_le_mul_right
  exact h

#print axioms fourRowLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

