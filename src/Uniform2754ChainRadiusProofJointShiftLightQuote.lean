import Uniform2754ChainRadiusProofJointShiftLightRow
import Uniform2754ChainRadiusProofJointShiftLightReduce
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



def quoteFees (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) : OwnerFee :=
  fun p t a D k => topDiv (joinedTable r n d l s b A p t a D k) R (LatePair.Joint.common (2^500) n)

theorem quoteFeesEq (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) :
    quoteFees R n d l r b s A = cubeFees R n d l r b s A := by
  funext p t a D k
  simp only [quoteFees,cubeFees,joinedTableEq]

theorem quoted (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r ≤ cutLanes n d w (n-w.k) L (quoteFees R n d m r (n-w.k) s w.x) := by
  rw [quoteFeesEq]
  exact cutCube _ _ _ _ _ _ _ _ ok

#print axioms quoted
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
