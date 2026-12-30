import SignLogLowerReturnRoom2752

/-! Bound the initial search allowance from the existing capacity
schedule. Group the two triangular bills by their common parent. -/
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

theorem searchPrice (l : Layer) (H : Heap) : potential l H ≤ startPrice l := by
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
  have twins : allowT l H (Finset.Ico 4 (count l)) ≤
      7 * (Schedule.squares l - capacity l 2 ^ 2) := by
    refine (allowT_le _).trans (Nat.mul_le_mul_left _ ?_)
    have pair := twinTriangles l (count l / 2) (by cases l <;> decide)
    rw [show 2 * (count l / 2) = count l by cases l <;> decide,
      Schedule.nonroot_squares] at pair
    exact pair
  have root := allowD_le l H
  have equal : capacity l 2 = capacity l 3 := Schedule.twin_cap l 1
  rw [← equal] at root
  unfold potential startPrice
  omega

#print axioms twinTriangles
#print axioms searchPrice
end Alias29.U2752.LogHeap.Logical.Traverse
