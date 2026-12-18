import Uniform2754ChainWarmProofInteger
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

#print axioms noCarry
#print axioms positivePool
