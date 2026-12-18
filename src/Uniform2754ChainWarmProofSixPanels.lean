import Uniform2754ChainWarmProofSixAt0
import Uniform2754ChainWarmProofSixAt1
import Uniform2754ChainWarmProofSixAt2
import Uniform2754ChainWarmProofSixAt3
import Uniform2754ChainWarmProofSixAt4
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

namespace SixPool
theorem panelChecks : PanelChecks := by
  intro c hc v hv f lf hf
  let x : Fin 4 := ⟨f-1,by omega⟩
  have fx : f = x.val+1 := by dsimp [x]; omega
  rw [fx]
  by_cases h : 4 < c
  · have z : tail c v (x.val+1) = 0 := by
      unfold tail banded lift scan
      have e : ∀ n, 4 < c+n := fun _ => by omega
      simp only [if_pos (e _),mul_zero,sum_const_zero]
    rw [z]
    interval_cases c <;> simp [panel]
  interval_cases c
  · have : v = 0 := by omega
    subst v
    exact panel00 x
  · interval_cases v
    · exact panel10 x
    · exact panel11 x
  · interval_cases v
    · exact panel20 x
    · exact panel21 x
    · exact panel22 x
  · interval_cases v
    · exact panel30 x
    · exact panel31 x
    · exact panel32 x
    · exact panel33 x
  interval_cases v
  · exact panel40 x
  · exact panel41 x
  · exact panel42 x
  · exact panel43 x
  · exact panel44 x
