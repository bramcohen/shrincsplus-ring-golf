import Uniform2754ChainWarmProofTraceCostWith
import Uniform2754ChainWarmProofTraceRear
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

namespace Shared

def legalCell (q : ℕ) (x : Label) (j : Index) :=
  x.2.1 ≤ q ∧ j.1 ≤ x.1 ∧ j.2.1+x.1 ≤ q

theorem inactive (q : ℕ) (hq : 5 ≤ q) (d : Fin 4) (B : WarmCore.Cube) (x : Label)
    (hx : x ∈ labels q) (j : Index) (hj : ¬legalCell q x j) :
    payment q d B x j = (fun _ _ _ => 0) := by
  funext e m v
  unfold payment
  split
  · rename_i h
    obtain ⟨rfl,h₁,h₂⟩ := h
    have : e.count ≤ q := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hx).1)
    simp only [legalCell,signature,Ticket.cell] at hj
    split at hj <;> omega
  rfl

theorem unused (q : ℕ) (d : Fin 4) (x : Label) (j : Index)
    (hj : j.2.1+j.1 < j.2.2) : price q d x j = 0 := by
  unfold price Ticket.cost
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro r _
  unfold Ticket.term
  have hz : sparseCell q j.2.1 j.2.2 j.1 r b
      (frontRow q d x.1 x.2.2.1 b.high)
      (backRow q (lateClass x.2.2.2 x.2.1) x.2.2.2 b.high j.1) = 0 := by
    simp only [sparseCell,Tight.loopEq]
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    split
    · omega
    rfl
  simp [hz]

end Shared
end Forward.RoundedRates.Send

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Shared
variable {i : Fin 28}

theorem evalZero (T : Frames i) (d : Fin 4) : evaluate T d (fun _ _ _ => 0) = 0 := by
  simp [evaluate, Send.collect,Send.purchase,Send.shift]

def compactCells (q : ℕ) (x : Send.Shared.Label) :=
  (Send.Shared.cells q).filter (fun j => Send.Shared.legalCell q x j ∧ j.2.2 ≤ j.2.1+j.1)

def compactCost (T : Frames i) (d : Fin 4) (A : Send.Shared.Label → Send.Shared.Index → ℚ) :=
  ∑ x ∈ Send.Shared.labels (i.val+1), ∑ j ∈ compactCells (i.val+1) x,
    A x j * evaluate T d (Send.Shared.payment (i.val+1) d WarmCore.Cube16B8.data x j)

theorem compactBound (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1) (A : Send.Shared.Label → Send.Shared.Index → ℚ)
    (ha : ∀ x ∈ Send.Shared.labels (i.val+1),∀ j ∈ compactCells (i.val+1) x,
      Send.Shared.price (i.val+1) d x j ≤ A x j) :
    jointCost T d ≤ compactCost T d A := by
  rw [compressedEq]
  apply sum_le_sum
  intro x hx
  have sub : compactCells (i.val+1) x ⊆ Send.Shared.cells (i.val+1) := filter_subset .. 
  rw [←sum_subset sub]
  · apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (ha x hx j hj) (evalNN T d (Send.Shared.paymentNN _ _ _ _ _))
  intro j hj h'
  by_cases valid : Send.Shared.legalCell (i.val+1) x j
  · have : j.2.1+j.1 < j.2.2 := lt_of_not_ge (fun hh => h' (mem_filter.mpr ⟨hj,valid,hh⟩))
    rw [Send.Shared.unused _ _ _ _ this,zero_mul]
  rw [Send.Shared.inactive _ h d _ x hx j valid,evalZero,mul_zero]

def coarsen (start q : ℕ) (d : Fin 4) (x : Send.Shared.Label) (j : Send.Shared.Index) :=
  Send.Sleep.upperCost start q d x.1 x.2.1 x.2.2.1 x.2.2.2 j.1 j.2.1 j.2.2

theorem grouped (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1) (start : ℕ) :
    jointCost T d ≤ compactCost T d (coarsen start (i.val+1) d) := by
  apply compactBound T d h
  intro x _ j hj
  obtain ⟨_,⟨a,b,c⟩,y⟩ := mem_filter.mp hj
  exact Send.Sleep.upperCostLe _ _ _ _ _ _ _ _ _ _ a (by omega) (by omega)

#print axioms grouped
