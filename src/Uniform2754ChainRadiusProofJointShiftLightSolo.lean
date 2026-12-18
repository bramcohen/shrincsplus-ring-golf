import Uniform2754ChainRadiusProofJointShiftLightShard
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
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk




theorem shardFree (R f s y h : ℕ) (hf : f ≠ 1) : shard R f s y h = 0 := by
  have free (j g : ℕ) : threeGroup j f g=0 := by
    simp only [threeGroup,upperCell,sumTo_eq,loopEq]
    refine sum_eq_zero fun r _ => ?_
    rw [if_neg (by decide : ¬ 2 < 2)]
    refine sum_eq_zero fun a _ => sum_eq_zero fun k _ => ?_
    split
    · have z : upF f a k=0 := by unfold upF;split <;> first | rfl | omega
      simp [z,raiseTicket]
    rfl
  simp only [shard,shardRow,sumTo_eq,multiplyEq,free,zero_mul,mul_zero,sum_const_zero,zeroTop]

def soloThree (R : ℕ) (d : Fin 4) (w : Window) :=
  let p := 1-w.k
  ∑ t ∈ admissibleAges (3-w.k) w.x p, ∑ k ∈ range 3,
    let h := 1+w.x-t-k
    coldRows 3 d w 0 0 (p-t) (2-k) *
      (hotRows 3 d w 0 0 t k * shard R 1 w.k (t-1) h +
       quietRows 3 d w 0 0 t k * shard R 1 w.k t h)

theorem soloThreeLe (R : ℕ) (d : Fin 4) (w : Window) (m : Mask)
    (hm : m ∈ Bands.first d) (hw : w.k≤1) :
    residualThree R d w w.k m ≤ if m.card=1 then soloThree R d w else 0 := by
  unfold residualThree
  dsimp only
  rw [if_pos rfl]
  let B (t k : ℕ) := fun a : Bool =>
    shard R m.card w.k (if a then t else t-1) (1+w.x-t-k)
  trans ∑ t ∈ admissibleAges (3-w.k) w.x (1-w.k), ∑ k ∈ range 3,
    coldRows 3 d w 0 0 (1-w.k-t) (2-k) *
      (hotRows 3 d w 0 0 t k * B t k false + quietRows 3 d w 0 0 t k * B t k true)
  · refine sum_le_sum fun t ht => sum_le_sum fun k _ => ?_
    have g (a : Bool) := threeFeeBound R d m w.k w.x t a k hm hw
    have u (a : Bool) := (g a).trans_eq (shardEq _ _ _ _ _ _ a _ hw (mem_filter.mp ht).2.1)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (u false))
      (Nat.mul_le_mul_left _ (u true)))
  split
  · next h => simp [B,soloThree,h]
  · next h => simp [B,shardFree R m.card _ _ _ h]

#print axioms soloThreeLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
