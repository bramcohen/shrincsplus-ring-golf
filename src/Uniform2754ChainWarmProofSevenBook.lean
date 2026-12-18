import Uniform2754ChainWarmProofTraceBookEmpty
import Uniform2754ChainWarmProofTraceEnd16Q7
import Uniform2754ChainWarmProofTraceEnd32Q7
import Uniform2754ChainWarmProofTraceEnd64Q7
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

namespace SevenPool
open Bulk.Capped (Supply Covers delivered)
open Forward.RoundedRates
open Forward.RoundedRates.Direct.Inverse
open Forward.RoundedRates.Direct.Inverse (End16Q7.w)
set_option maxHeartbeats 3000000

open Bulk.Capped.Empty
theorem by16 : Bulk.Capped.Empty.Col 16 7 End16Q7.w End16Q7.wild := ⟨rfl,(End16Q7.paid 6 (by decide)).2,End16Q7.compareWild⟩
theorem by32 : Bulk.Capped.Empty.Col 32 7 End32Q7.w End32Q7.wild := ⟨rfl,(End32Q7.paid 6 (by decide)).2,End32Q7.compareWild⟩
theorem by64 : Bulk.Capped.Empty.Col 64 7 End64Q7.w End64Q7.wild := ⟨rfl,(End64Q7.paid 6 (by decide)).2,End64Q7.compareWild⟩
def book := Bulk.Capped.Empty.supply End16Q7.wild End32Q7.wild End64Q7.wild
theorem payable (x : ℕ → ℚ) (hx : ∀ l ≤ 7,Bulk.Capped.endpointCost 6 (.inr l) ≤ x l)
    (amount : ℚ) (ok : (book x).amount 6 (2^192) ≤ amount) :
    Tight.Witness (2^500) 6 amount :=
  Bulk.Capped.Empty.combine 6 (by decide) by16 by32 by64 x hx amount ok

#print axioms payable
