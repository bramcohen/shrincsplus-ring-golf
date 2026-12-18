import Uniform2754ChainWarmProofSixBook
import Uniform2754ChainWarmProofSixGuards
import Uniform2754ChainWarmProofSixPanels
import Uniform2754ChainWarmProofSixStart0
import Uniform2754ChainWarmProofSixStart1
import Uniform2754ChainWarmProofSixStart2
import Uniform2754ChainWarmProofSixStart3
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
set_option maxHeartbeats 30000000

def totalFee (l : ℕ) := ∑ d : Fin 4,SixPool.upper d l

theorem cost (l : ℕ) (hl : l ≤ 6) : Bulk.Capped.endpointCost 5 (.inr l) ≤ totalFee l := by
  apply sum_le_sum
  intro d _
  have b := startBound ⟨frontMenu,backMenu⟩ panelChecks 16 d l hl
  rw [thinEq] at b
  have t : max 0 (thin d l) ≤ SixPool.upper d l := by
    let i : Fin 7 := ⟨l,by omega⟩
    fin_cases d
    · exact thinAt0 i
    · exact thinAt1 i
    · exact thinAt2 i
    · exact thinAt3 i
  exact (max_le_max le_rfl b).trans t

theorem invoice : (book totalFee).amount 5 (2^192) ≤ 670876215/10^9 := by
  decide +kernel

theorem loadSix : Tight.Witness (2^500) 5 (670876215/10^9) :=
  payable totalFee cost _ invoice

#print axioms loadSix
