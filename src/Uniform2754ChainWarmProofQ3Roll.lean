import Uniform2754ChainWarmProofQ3MiddleA
import Uniform2754ChainWarmProofQ3MiddleB
import Uniform2754ChainWarmProofQ3MiddleC
import Uniform2754ChainWarmProofQ3MiddleD
import Uniform2754ChainWarmProofQ3MiddleE
import Uniform2754ChainWarmProofQ3Sweep0
import Uniform2754ChainWarmProofQ3Sweep1
import Uniform2754ChainWarmProofQ3Sweep2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Bulk
theorem widthFree (i : Fin 3) (p : ℕ) (hp : p<5) (l : ℕ) :
    majorant (A3 (Event.width i)) p l = majorant (A3 (Event.width 0)) p l := by
  have z : index p ≠ 1 := by
    intro h
    have eq := congrArg Fin.val h
    simp [index] at eq
    omega
  funext n j
  simp [majorant,A3,lanes,shelf,z]

theorem sharedColumn (i : Fin 3) (p : ℕ) (hp : p≤5) :
    cutoffQ3 i p = cutoffQ3 0 p := by
  funext l
  rcases l with _|⟨_|⟨_|⟨_|l⟩⟩⟩ <;> fin_cases i <;> interval_cases p <;> rfl

theorem allRolls : ∀ i,localSweep i := by
  intro i p
  by_cases h : p.val < 5
  · intro l
    rw [widthFree i p.val h,sharedColumn i p.val (by omega),sharedColumn i (p.val+1) (by omega)]
    fin_cases p
    · exact passedMiddleA 0 l
    · exact passedMiddleC 0 l
    · exact passedMiddleD 0 l
    · exact passedMiddleB 0 l
    · exact passedMiddleE 0 l
    all_goals simp at h
  have z : p=5 ∨ p=6 := by omega
  fin_cases i <;> rcases z with rfl|rfl
  · exact passedSweep0 0
  · exact passedSweep0 1
  · exact passedSweep1 0
  · exact passedSweep1 1
  · exact passedSweep2 0
  · exact passedSweep2 1
#print axioms allRolls
