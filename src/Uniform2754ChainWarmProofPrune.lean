import Uniform2754ChainWarmProofInteger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open Wide.History2754.Draws
noncomputable section
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
section
/-- There are no carries between valid columns. Every contributing pair has a unique
    common-label count and degree. -/
theorem noCarry {q p y s r a h e j : ℕ}
    (budget : p+s ≤ q) (degree : y ≤ q)
    (front : h ≤ a) (back : j ≤ e) (pick : r ≤ h) (split : s+r ≤ e) :
    (q+1)*p+y = (q+1)*a+(h-r)+((q+1)*(e-s-r)+j) ↔
    p = a+(e-s-r) ∧ y = h-r+j := by
  rw [show (q+1)*a+(h-r)+((q+1)*(e-s-r)+j) =
    (q+1)*(a+(e-s-r))+(h-r+j) by ring]
  constructor
  · intro eq
    have x : p = a+(e-s-r) := by
      rcases lt_trichotomy p (a+(e-s-r)) with l|l|l
      · have t := Nat.mul_le_mul_left (q+1) l
        rw [Nat.mul_succ] at t
        omega
      · exact l
      · have t := Nat.mul_le_mul_left (q+1) l
        rw [Nat.mul_succ] at t
        omega
    exact ⟨x,by rw [x] at eq;omega⟩
  rintro ⟨rfl,rfl⟩
  rfl

/-- Split exact cells from pooled cells. Each outer contribution is charged once. -/
theorem positivePool {I G : Type} [DecidableEq G] [Fintype G]
    (rows : Finset I) (inside : I → Bool) (group : I → G)
    (K F H : I → ℚ) (X Y : G → ℚ)
    (k : ∀ i ∈ rows, 0 ≤ K i) (f : ∀ i ∈ rows, 0 ≤ F i) (h : ∀ i ∈ rows, 0 ≤ H i)
    (x : ∀ i ∈ rows, inside i = false → F i ≤ X (group i))
    (y : ∀ i ∈ rows, inside i = false → H i ≤ Y (group i)) :
    ∑ i ∈ rows, K i * (F i * H i) ≤
      (∑ i ∈ rows.filter (fun i => inside i), K i * (F i * H i)) +
      ∑ g, (∑ i ∈ rows.filter (fun i => inside i = false ∧ group i = g), K i) * (X g * Y g) := by
  simp only [sum_mul, sum_filter]
  rw [sum_comm (s := univ), ←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  cases hin : inside i with
  | true => simp
  | false =>
    simp
    exact mul_le_mul_of_nonneg_left (mul_le_mul (x i hi hin) (y i hi hin) (h i hi)
      ((f i hi).trans (x i hi hin))) (k i hi)
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
