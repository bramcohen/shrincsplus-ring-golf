import Uniform2754ChainWarmProofTraceSleepShift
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
def paid (e : Ticket) (D : EndCharges) (v : Mask) (c : ℕ) :=
  ∑ k ∈ (range (e.follow+e.arrivals+1)).filter (fun k => min 6 k = c),
    D v e.follow e.arrivals e.late k

def folded (e : Ticket) (q : ℕ) (D : EndCharges) (v : Mask) (s p y : ℕ) :=
  constant e s p * ∑ i ∈ range (size (recent e.recent e.special)+1),
    (ages e q p i:ℚ) * ∑ c ∈ range 7,
      paid e D v c * standby e q s p y i c

theorem foldedEq (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) (v : Mask) (s p y : ℕ) :
    e.mass q d D v s p y = folded e q D v s p y := by
  unfold Ticket.mass folded
  simp only [shifted, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have key : ∀ k ∈ range (e.follow+e.arrivals+1), min 6 k ∈ range 7 :=
    fun k _ => mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to key]
  apply sum_congr rfl
  intro c _
  simp only [paid, sum_mul, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]
  ring

def reduced (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) (m v : Mask) :=
  ∑ s ∈ range (e.count-e.follow+1), ∑ p ∈ range (q-(e.count+e.arrivals)+1),
    ∑ y ∈ range (q+1), Ticket.cost q d e.count (e.cell q d 0).limit m v s p y *
      folded e q D v s p y

theorem reducedEq (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) :
    e.contract q d D = reduced e q d D := by
  funext m v
  simp only [Ticket.contract,foldedEq,reduced]

#print axioms reducedEq
