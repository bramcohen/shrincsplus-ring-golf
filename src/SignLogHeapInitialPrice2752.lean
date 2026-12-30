import SignLogHeapCostBound2752
import SignLogHeapSchedule2752
import SignLogHeapStartSeek2752
import SignLogOfferSupply2752

/-! The initial offer price, including installation. See SignLogOfferSlack2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem twinTriangles (l : Layer) (n : ℕ) (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 4 (2*n), tri (capacity l j) ≤
      ∑ i ∈ Finset.Ico 2 n, Schedule.pair l i := by
  induction n, hn using Nat.le_induction with
  | base => change (∑ j ∈ Finset.Ico 4 4, tri (capacity l j)) ≤ _; simp
  | succ i hi ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,
      Finset.sum_Ico_succ_top (show 4 ≤ 2*i+1 by omega),
      Finset.sum_Ico_succ_top (show 4 ≤ 2*i by omega),
      Finset.sum_Ico_succ_top hi,add_assoc]
    apply Nat.add_le_add ih
    rw [Schedule.pair,← Schedule.twin_cap l i]
    have b := Nat.mul_le_mul_left (capacity l (2*i)) (Nat.sub_le (capacity l (2*i)) 1)
    unfold tri
    omega

theorem twinAllowance_le (l : Layer) (H : Heap) : allowT l H (Finset.Ico 4 (count l)) ≤
      7 * (Schedule.squares l - capacity l 2 ^ 2) := by
  refine (allowT_le _).trans (Nat.mul_le_mul_left _ ?_)
  have pair := twinTriangles l (count l / 2) (by cases l <;> decide)
  rw [show 2 * (count l / 2) = count l by cases l <;> decide,
      Schedule.nonroot_squares] at pair
  exact pair

theorem searchPriceCore (l : Layer) (H : Heap) :
    potential l H ≤ 320 * Schedule.total l +
      11 * (Schedule.squares l - capacity l 2 ^ 2) + allowD l H := by
  have free : freeSlots l H ≤ Schedule.total l := by
    unfold freeSlots
    rw [← Schedule.cap_sum l]
    exact Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
  have quad : Qpot l H ≤ 4 * (Schedule.squares l - capacity l 2 ^ 2) := by
    unfold Qpot
    rw [← Schedule.nonroot_squares l]
    apply Nat.mul_le_mul_left
    apply Finset.sum_le_sum
    intro i _
    rw [Schedule.pair,← Schedule.twin_cap l i]
    unfold cellQ
    exact Nat.sub_le _ _
  have twins := twinAllowance_le l H
  unfold potential
  omega

open SignerLog.Scan.Offers (initialCap credit work)

theorem emptyPrice (l : Layer) : potential l H₀ ≤ initialCap l := by
  have empty (j : ℕ) : childAllow H₀ j = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [show bucketLen H₀ j b = 0 from rfl]
    simp
  have root : allowD l H₀ = 2560 * capacity l 2 := by
    rw [allowD,empty,empty]
    change 1280 * (capacity l 2 + capacity l 3) + 0 + 0 = _
    rw [← show capacity l 2 = capacity l 3 from Schedule.twin_cap l 1]
    omega
  have bound := searchPriceCore l H₀
  rw [root] at bound
  exact bound

theorem initial_search_room (l : Layer) :
    40 + SignerLog.Scan.PathWindow.setupCost l +
      (potential l H₀ + 62 * (credit l + 1) + (12*320 + 2627)) ≤ work l := by
  have := emptyPrice l
  have room := SignerLog.Scan.Offers.initial_room l
  omega

#print axioms twinTriangles
#print axioms twinAllowance_le
#print axioms searchPriceCore
#print axioms emptyPrice
#print axioms initial_search_room
end Alias29.U2752.LogHeap.Logical.Traverse
