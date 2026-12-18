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

def rates : ℕ → ℕ → ℕ → ℕ
  | 1,0,0 => 2929955967310611543815155890405808459584685817602112908541186867892479067206082622548
  | 1,0,1 => 2940509388060683784860299587402441129319694129911013415195595795584585816045943464620
  | 1,0,2 => 6520068956714945420064712683354546675148652665919963556722244671481142395951029212585
  | 1,0,3 => 12372889410093747478500991947829842613532512468291733273296052007906376697196418138496
  | 0,0,0 => 173220701699055857643144503135939951779194130083666144419112871851303956889050719
  | 0,0,1 => 173351324281974408838751036031829951088489332681176485799212286031808701071183545
  | 0,0,2 => 357264543484845418671371655300350623328623906070257289509906308003713576043061063
  | 0,0,3 => 645166929403918093602043700485934294582716791975042539475250228247362963697581761
  | _,_,_ => 0

theorem check100 : shard gridUnit 1 1 0 0 = rates 1 0 0 := by decide +kernel
theorem check101 : shard gridUnit 1 1 0 1 = rates 1 0 1 := by decide +kernel
theorem check102 : shard gridUnit 1 1 0 2 = rates 1 0 2 := by decide +kernel
theorem check103 : shard gridUnit 1 1 0 3 = rates 1 0 3 := by decide +kernel
theorem check000 : shard gridUnit 1 0 0 0 = rates 0 0 0 := by decide +kernel
theorem check001 : shard gridUnit 1 0 0 1 = rates 0 0 1 := by decide +kernel
theorem check002 : shard gridUnit 1 0 0 2 = rates 0 0 2 := by decide +kernel
theorem check003 : shard gridUnit 1 0 0 3 = rates 0 0 3 := by decide +kernel
theorem check010 : shard gridUnit 1 0 1 0 = rates 0 1 0 := by decide +kernel
theorem check011 : shard gridUnit 1 0 1 1 = rates 0 1 1 := by decide +kernel
theorem check012 : shard gridUnit 1 0 1 2 = rates 0 1 2 := by decide +kernel
theorem check013 : shard gridUnit 1 0 1 3 = rates 0 1 3 := by decide +kernel
theorem prices (s y h : ℕ) (hs : s≤1) (hy : y≤1-s) (hh : h≤3) :
    shard gridUnit 1 s y h = rates s y h := by
  have order : (s=0 ∧ y=0) ∨ (s=0 ∧ y=1) ∨ (s=1 ∧ y=0) := by omega
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> interval_cases h
  · exact check000
  · exact check001
  · exact check002
  · exact check003
  · exact check010
  · exact check011
  · exact check012
  · exact check013
  · exact check100
  · exact check101
  · exact check102
  · exact check103
#print axioms prices
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
