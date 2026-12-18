import Uniform2754ChainWarmProofPool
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

/-- The unique second-menu indices are determined before any menu lookup. -/
def sparseCell (q p y s r : ℕ) (b : Region) (F G : ℕ → ℕ → ℕ) :=
  loop (fun a => loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket q a (F a h) * leftWeight b r a h) *
      (raiseTicket q e (G e j) * rightWeight b s r e j)
    else 0) (a+1)) (q+1)

theorem sparseEq {q p y s r : ℕ} (budget : p+s ≤ q) (degree : y ≤ q)
    (b : Region) (F G : ℕ → ℕ → ℕ) :
    integerCell q (leftWeight b r) (fun u k => (q+1)*u+(k-r))
      (rightWeight b s r) (fun e k => (q+1)*(e-s-r)+k) F G ((q+1)*p+y) =
    sparseCell q p y s r b F G := by
  simp only [integerCell,sparseCell,loopEq]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro h hh
  rw [mem_range] at hh
  let valid := r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ y-(h-r) ≤ p-a+s+r
  have unique : ∀ e j, j ≤ e →
      (q+1)*p+y = (q+1)*a+(h-r)+((q+1)*(e-s-r)+j) →
      leftWeight b r a h ≠ 0 → rightWeight b s r e j ≠ 0 →
      valid ∧ e = p-a+s+r ∧ j = y-(h-r) := by
    intro e j je eq l t
    have rh : r ≤ h := by
      by_contra bad
      simp [leftWeight,Nat.choose_eq_zero_of_lt (not_le.mp bad)] at l
    have sr : s+r ≤ e := by
      by_contra bad
      simp [rightWeight,bad] at t
    have z := (noCarry budget degree (by omega : h ≤ a) je rh sr).mp eq
    unfold valid
    omega
  have off : ∀ e j, j ≤ e → ¬(valid ∧ e = p-a+s+r ∧ j = y-(h-r)) →
      (if (q+1)*p+y = (q+1)*a+(h-r)+((q+1)*(e-s-r)+j) then
        (raiseTicket q a (F a h) * leftWeight b r a h) *
        (raiseTicket q e (G e j) * rightWeight b s r e j) else 0) = 0 := by
    intro e j je bad
    split
    · rename_i eq
      by_cases l : leftWeight b r a h = 0
      · simp [l]
      by_cases t : rightWeight b s r e j = 0
      · simp [t]
      exact (bad (unique e j je eq l t)).elim
    rfl
  by_cases z : valid
  · rw [if_pos z,sum_eq_single_of_mem (p-a+s+r) (mem_range.mpr (by unfold valid at z;omega))]
    · rw [sum_eq_single_of_mem (y-(h-r)) (mem_range.mpr (by unfold valid at z;omega))]
      · rw [if_pos]
        unfold valid at z
        apply (noCarry budget degree (by omega) (by omega) (by omega) (by omega)).mpr
        omega
      intro j hj ne
      exact off _ _ (by simpa using hj) (by simp [ne])
    intro e he ne
    apply sum_eq_zero
    intro j hj
    exact off _ _ (by simpa using hj) (by simp [ne])
  rw [if_neg z]
  apply sum_eq_zero
  intro e _
  apply sum_eq_zero
  intro j hj
  exact off _ _ (by simpa using hj) (by simp [z])

#print axioms sparseEq
