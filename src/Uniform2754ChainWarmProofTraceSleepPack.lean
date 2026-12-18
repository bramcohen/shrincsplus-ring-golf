import Uniform2754ChainWarmProofTraceSleepDot
import Uniform2754ChainWarmProofTraceJointWitness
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

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
def radix (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s : ℕ) :=
  2 ^ ((word e q d B m v s 1).log2+1)

theorem fit (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) (s : ℕ) :
    word e q d B m v s 1 < radix e q d B m v s :=
  Nat.lt_log2_self

def packed (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (m v : Mask) :=
  if e.count ≤ q then
    ∑ s ∈ range (e.count-e.follow+1), dot e q d B m v s (radix e q d B m v s)
  else reduced e q d (Send.endPrice B) m v

theorem packedEq (e : Ticket) (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) :
    e.contract q d (Send.endPrice B) = packed e q d B := by
  rw [reducedEq]
  funext m v
  unfold packed
  split
  next h =>
    apply sum_congr rfl
    intro s hs
    exact dotEq _ _ _ _ _ _ _ _ h (Nat.le_of_lt_succ (mem_range.mp hs)) (fit ..)
  rfl

#print axioms packedEq
