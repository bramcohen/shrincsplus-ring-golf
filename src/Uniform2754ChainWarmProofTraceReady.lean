import Uniform2754ChainWarmProofTraceRootFast
import Uniform2754ChainWarmProofTraceSupply
import Uniform2754ChainWarmProofTraceAgeLink
import Uniform2754ChainWarmProofTraceCube16B1
import Uniform2754ChainWarmProofTraceCube32B1
import Uniform2754ChainWarmProofTraceCube64B1
import Uniform2754ChainWarmProofTraceCube16B7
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

namespace Bulk.Capped
open Forward.RoundedRates

def grid : Books :=
  ⟨WarmCore.Cube16B1.data,WarmCore.Cube32B1.data,WarmCore.Cube64B1.data,WarmCore.Cube16B7.data⟩

theorem validated : Correct grid :=
  ⟨WarmCore.Cube16B1.valid,WarmCore.Cube32B1.valid,WarmCore.Cube64B1.valid,WarmCore.Cube16B7.valid⟩

def delivered (i : Fin 28) (K : Fin 3 → Forward.PolicyRow) :=
  Forward.Fast.trio (quoteTable grid) i (2^192) K

def endpointCost (i : Fin 28) (r : Forward.Row) :=
  ∑ d,Forward.RoundedRates.terminal (i.val+1) d r

theorem fastWitness (i : Fin 28) (h : 3 ≤ i.val+1) (K : Fin 3 → Forward.PolicyRow)
    (g : Supply) (carry : Covers (delivered i K) (i.val+1) g)
    (hf : ∀ s ∈ g.states, endpointCost i (.inl s) ≤ g.fees (.inl s))
    (hw : ∀ l ≤ i.val+1, endpointCost i (.inr l) ≤ g.fees (.inr l))
    (x : ℚ) (bounded : g.amount i (2^192) ≤ x) : Tight.Witness (2^500) i x := by
  have hi : 0 < (2^192:ℕ) := by positivity
  have le := Forward.Fast.joined (usable grid validated) i K hi h
  rw [viaEq] at le
  exact ⟨_,le.trans ((extent i (delivered i K) g carry (endpointCost i) hf hw (2^192)).trans bounded)⟩

#print axioms validated
#print axioms fastWitness
