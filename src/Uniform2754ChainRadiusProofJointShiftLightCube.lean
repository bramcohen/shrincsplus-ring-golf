import Uniform2754ChainRadiusProofJointShiftLightSum
import Uniform2754ChainWarmProofTraceUse
import Uniform2754ChainWarmProofTraceCube16B8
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

def cubeRank (s : ℕ) (v : Mask) (p y j : ℕ) :=
  if j ≤ s+p then
    if s+p≤28 ∧ y≤p then
      finalCeiling WarmCore.Cube16B8.data (s+p) p y j (maskSlot v)
    else directRank (2^500) s v p y j
  else 0

theorem cubeRankBound (s : ℕ) (v : Mask) (p y j : ℕ) :
    directRank (2^500) s v p y j ≤ cubeRank s v p y j := by
  unfold cubeRank
  split
  · next hj =>
    split
    · next h =>
      rw [directRank,if_pos hj]
      exact lastLayer WarmCore.Cube16B8.valid h.1 h.2 hj (maskSlot v)
    exact le_rfl
  · next hj => simp [directRank,hj]

def cubeTable (r n : ℕ) (d : Fin 4) (l : Mask) (s b A p t : ℕ) (a : Bool) (D k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v p (if a then t else t-1) j) (fun _ =>
      let z := neutral n d s r b A p t j
      if r=0 then directRow z n d b l v D k else directRowG r z n d b l v D k)) (n+1)

def cubeFees (R n : ℕ) (d : Fin 4) (m : Mask) (r b s A : ℕ) : OwnerFee :=
  fun p t a D k => topDiv (cubeTable r n d m s b A p t a D k) R (LatePair.Joint.common (2^500) n)

theorem cubeFeesBound (R n : ℕ) (d : Fin 4) (m : Mask) (r b s A p t : ℕ)
    (a : Bool) (D k : ℕ) :
    chosenFees R n d m r b s A p t a D k ≤ cubeFees R n d m r b s A p t a D k := by
  have mono : ∀ x y, x ≤ y → topDiv x R (LatePair.Joint.common (2^500) n) ≤ topDiv y R (LatePair.Joint.common (2^500) n) :=
    fun _ _ h => Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _)
  by_cases h : r=0
  · subst r
    simp only [chosenFees,if_true,basicWords,cubeFees]
    apply mono
    simp only [directTable,cubeTable,sumTo_eq,multiplyEq,if_true]
    exact sum_le_sum fun v _ => sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (cubeRankBound _ _ _ _ _)
  · simp only [chosenFees,if_neg h,groupWords,cubeFees]
    apply mono
    simp only [directTableG,cubeTable,sumTo_eq,multiplyEq,if_neg h]
    exact sum_le_sum fun v _ => sum_le_sum fun j _ =>
      Nat.mul_le_mul_right _ (cubeRankBound _ _ _ _ _)

def cubeContract (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  column n d w (cubeFees R n d m r (n-w.k) s w.x)

theorem cubeContractBound (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    cached R n d w s m r ≤ cubeContract R n d w s m r := by
  rw [cubeContract,columnEq,cached]
  unfold splitLanes
  exact sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun D _ => sum_le_sum fun k _ =>
    Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _))
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _)))

#print axioms cubeContractBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
