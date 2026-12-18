import Uniform2754ChainWarmProofTraceGroups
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace Upper

abbrev Offers := Bool → Key → ℕ → ℕ

theorem bound {R : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    (v : Offers) (up : ∀ x ∈ I, ∀ j ≤ b.live, ∀ z, price P unit u p x z j ≤ v z x j)
    (fit : ∀ z,batch 1 (b.live+1) I w (v z) < R) (f : Row → ℚ) (nn : ∀ r,0 ≤ f r) :
    rank k q (lanes P unit u) K p (keyMass I w d) f ≤
    readBatch R (b.live+1) (batch R (b.live+1) I w (v false)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (batch R (b.live+1) I w (v true)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [batchExact _ _ _ (fit false),batchExact _ _ _ (fit true),←sum_add_distrib]
  unfold rank keyMass
  apply sum_le_sum
  intro x hx
  have h := up x hx
  rw [←same x hx] at h ⊢
  simp only [bucketNext,←mul_add,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  have e := h j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  simp only [←priceEq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (e false)) (by positivity)) (nn _))
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (e true)) (by positivity)) (nn _))

def expanded (v : Offers) (unit p d scale : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) : SumAt Row := fun f =>
  ∑ b ∈ Y,
    let hits := I.filter (fun x => bucket x = b)
    let data := fun z => batch (R b) (b.live+1) hits w (v z)
    rounded (R b) (b.live+1) (data false) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 0))) +
    rounded (R b) (b.live+1) (data true) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 1)))

theorem rankTable {unit d scale : ℕ} (P : Shelf) (u p k q : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) (hd : 0 < d) (hi : 0 < scale) (hp : 0 < unit)
    (groups : ∀ s ∈ I, bucket s ∈ Y)
    (v : Offers) (up : ∀ x ∈ I, ∀ j ≤ x.live+x.arrivals, ∀ z, price P unit u p x z j ≤ v z x j)
    (fit : ∀ b ∈ Y, ∀ z,batch 1 (b.live+1) (I.filter (fun x => bucket x = b)) w (v z) < R b) :
    Dominates (rank k q (lanes P unit u) K p (keyMass I w d)) (expanded v unit p d scale K I Y w R) := by
  intro f nn
  unfold expanded rank keyMass
  rw [←sum_fiberwise_of_maps_to groups]
  apply sum_le_sum
  intro b hb
  refine (bound P unit u p k q K _ w d b (fun x h => (mem_filter.mp h).2)
    v ?_ (fit b hb) f nn).trans ?_
  · intro x hx
    rw [←(mem_filter.mp hx).2]
    exact up x (mem_filter.mp hx).1
  exact add_le_add
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1

#print axioms rankTable
