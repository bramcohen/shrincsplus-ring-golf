import Uniform2754ChainWarmProofSevenBook
import Uniform2754ChainWarmProofSevenGuards
import Uniform2754ChainWarmProofSevenPackedPanels
import Uniform2754ChainWarmProofSevenPackedStart0
import Uniform2754ChainWarmProofSevenPackedStart1
import Uniform2754ChainWarmProofSevenPackedStart2
import Uniform2754ChainWarmProofSevenPackedStart3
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

namespace SevenPool.Packed
set_option maxHeartbeats 30000000

def totalFee (l : ℕ) := ∑ d : Fin 4,SevenPool.Packed.upper d l

theorem cost (l : ℕ) (hl : l ≤ 7) : Bulk.Capped.endpointCost 6 (.inr l) ≤ totalFee l := by
  apply sum_le_sum
  intro d _
  have b := startBound ⟨frontMenu,backMenu⟩ panelChecks 16 d l hl
  rw [thinEq] at b
  have t : max 0 (thin d l) ≤ SevenPool.Packed.upper d l := by
    let i : Fin 8 := ⟨l,by omega⟩
    fin_cases d
    · exact thinAt0 i
    · exact thinAt1 i
    · exact thinAt2 i
    · exact thinAt3 i
  exact (Forward.RoundedRates.Send.looseUpper Bulk.Capped.validated.m WarmCore.Cube16B8.valid
    (q:=7) (by decide) d hl).trans ((max_le_max le_rfl b).trans t)

theorem invoice : (book totalFee).amount 6 (2^192) ≤ 3953141624/10^9 := by
  decide +kernel

theorem loadSeven : Tight.Witness (2^500) 6 (3953141624/10^9) :=
  payable totalFee cost _ invoice

#print axioms loadSeven
