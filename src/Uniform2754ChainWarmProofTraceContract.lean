import Uniform2754ChainWarmProofTraceTicket
import Uniform2754ChainWarmProofPrune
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
namespace Ticket
theorem nonnegative (e : Ticket) (q : ℕ) (d : Fin 4) (m v : Mask) (i : ℕ) :
    0 ≤ e.subtotal q d m v i := by
  unfold subtotal
  iterate 3
    apply sum_nonneg
    intro _ _
  apply mul_nonneg
  · unfold cost
    iterate 2
      apply sum_nonneg
      intro _ _
    unfold term norm
    exact div_nonneg (by positivity) (mul_nonneg (factorOk ..).le (factorOk ..).le)
  unfold PhysicalSum.ChainRim.Temperature.cost
  apply (PhysicalSum.ChainRim.Temperature.bounds _ _ _ _ _ _ _ _ _ ?_).1
  intro b hb
  simp only [cell,five,List.mem_cons,List.not_mem_nil] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | norm_num

theorem priceSum (e : Ticket) (q : ℕ) (d : Fin 4) (m v : Mask) (i : ℕ) (he : e.count ≤ q) :
    e.price sharedRaw.expand q d m v i =
      ∑ s ∈ range (e.count-e.follow+1), ∑ p ∈ range (q-(e.count+e.arrivals)+1),
        ∑ y ∈ range (q+1),
          cost q d e.count (e.cell q d 0).limit m v s p y *
            PhysicalSum.ChainRim.Temperature.cost (e.cell q d i).ctx s p y := by
  rw [exactTotal _ _ _ _ _ _ he,max_eq_right (nonnegative ..)]
  rfl

def mass (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) (v : Mask) (s p y : ℕ) :=
  ∑ i ∈ range (e.follow+e.arrivals+1),
    D v e.follow e.arrivals e.late i *
    PhysicalSum.ChainRim.Temperature.cost (e.cell q d i).ctx s p y

def contract (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) (m v : Mask) :=
  ∑ s ∈ range (e.count-e.follow+1), ∑ p ∈ range (q-(e.count+e.arrivals)+1),
    ∑ y ∈ range (q+1), cost q d e.count (e.cell q d 0).limit m v s p y *
      e.mass q d D v s p y

theorem chargeEq (e : Ticket) (q : ℕ) (d : Fin 4) (D : EndCharges) (m v : Mask) (he : e.count ≤ q) :
    ∑ i ∈ range (e.follow+e.arrivals+1),
      D v e.follow e.arrivals e.late i * e.price sharedRaw.expand q d m v i =
      e.contract q d D m v := by
  simp only [priceSum _ _ _ _ _ _ he,contract,mass,mul_sum]
  iterate 3
    rw [sum_comm]
    apply sum_congr rfl
    intro _ _
  apply sum_congr rfl
  intro i _
  exact mul_left_comm .. 

end Ticket

def contracted (k q : ℕ) (d : Fin 4) (D : EndCharges) (m v : Mask)
    (r : Marked) (j n t h c z : ℕ) :=
  if n < k then (receipt q d r j n t h c z).contract q d D m v else 0

theorem settleEq (k q : ℕ) (d : Fin 4) (D : EndCharges) (m v : Mask) (r : Marked) (j : ℕ)
    (hr : r.base.lit ≤ q) :
    settle k q d sharedRaw.expand D m v r j = contracted k q d D m v r j := by
  funext n t h c z
  unfold settle contracted
  split
  · exact Ticket.chargeEq (receipt q d r j n t h c z) q d D m v hr
  rfl

theorem finalEq (u k q : ℕ) (d : Fin 4) (D : EndCharges) (m : Mask) (j : ℕ)
    (r : Marked) (hr : r.base.lit ≤ q) :
    lastCharge u k q d sharedRaw.expand D m j r =
      ∑ v : Mask,Offset.planned (r.step j 0 0 0 0)
        (q-(r.step j 0 0 0 0).base.size) (current u 8) (contracted k q d D m v r j) := by
  rw [settleExact]
  simp only [settleEq _ _ _ _ _ _ _ _ hr]

#print axioms finalEq
