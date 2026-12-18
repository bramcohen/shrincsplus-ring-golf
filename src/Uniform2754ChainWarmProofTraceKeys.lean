import Uniform2754ChainWarmProofTraceCompact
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

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Shared
variable {i : Fin 28}

abbrev Item := Send.Shared.Label × Send.Shared.Index

def menuAt (q : ℕ) (d : Fin 4) (a : Item) :=
  Send.Shared.price q d a.1 a.2

def activeKeys (q : ℕ) : Finset Item :=
  ((Send.Shared.labels q) ×ˢ (Send.Shared.cells q)).filter (fun a => a.2 ∈ compactCells q a.1)

def massAt (T : Frames i) (d : Fin 4) (a : Item) :=
  evaluate T d (Send.Shared.payment (i.val+1) d WarmCore.Cube16B8.data a.1 a.2)

theorem keysBound (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1) :
    jointCost T d ≤ ∑ a ∈ activeKeys (i.val+1),menuAt (i.val+1) d a * massAt T d a := by
  have b := compactBound T d h (Send.Shared.price (i.val+1) d) (fun _ _ _ _ => le_rfl)
  unfold activeKeys
  rw [sum_filter,sum_product]
  refine b.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  rw [←sum_filter]
  have : (Send.Shared.cells (i.val+1)).filter (fun j => j ∈ compactCells (i.val+1) x) =
      compactCells (i.val+1) x := by
    ext j
    simp [compactCells]
  rw [this]
  rfl

variable {κ : Type} [DecidableEq κ]

def combined (T : Frames i) (d : Fin 4) (K : Item → κ) (k : κ) :=
  ∑ a ∈ (activeKeys (i.val+1)).filter (fun a => K a = k),massAt T d a

theorem groupedBound (T : Frames i) (d : Fin 4) (h : 5 ≤ i.val+1)
    (K : Item → κ) (S : Finset κ) (U V : κ → ℚ)
    (inside : ∀ a ∈ activeKeys (i.val+1), K a ∈ S)
    (prices : ∀ a ∈ activeKeys (i.val+1),menuAt (i.val+1) d a ≤ U (K a))
    (nn : ∀ k ∈ S, 0 ≤ U k)
    (mass : ∀ k ∈ S,combined T d K k ≤ V k) :
    jointCost T d ≤ ∑ k ∈ S,U k * V k := by
  apply (keysBound T d h).trans
  rw [←sum_fiberwise_of_maps_to inside]
  apply sum_le_sum
  intro k hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass k hk) (nn k hk))
  unfold combined
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [←(mem_filter.mp ha).2]
  exact mul_le_mul_of_nonneg_right (prices a (mem_filter.mp ha).1)
    (evalNN T d (Send.Shared.paymentNN _ _ _ _ _))

#print axioms groupedBound
