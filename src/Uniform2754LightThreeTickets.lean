import Uniform2754LightThreeCost
import Uniform2754LightJoinedTickets
import Uniform2754LightGroupMenu
import Uniform2754LightFirstThree

/-! UNTESTED. At load three the first ticket is free. No seventh
prefix column, terminal data table or first-source witness is needed. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem joined_three_of_charges (p : Fin 3 → ℕ → Menu)
    (base : ∀ i, p i 0 = groupMenu Lcap)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) 3 (p i (m+1)) (p i m))
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (ordinary : Fin 3 → ℕ → Window → ℕ) (wild : Fin 3 → ℕ → ℕ → ℕ)
    (prefixes : ∀ i : Fin 3, ∀ j < 6, ∀ k ≤ 3, prefixSlice 3 k
      (Reuse.prescribed grid (Event.width i) 3 (settings3 i 2).1 (settings3 i 2).2 j)
      (ordinary i j) (wild i j) = true)
    (charges : ∀ i : Fin 3, ∀ a, 1 ≤ a → a < 8 → ticketCharge (Event.width i) 3
      (fun _ => 0) (p i) (fun r => (bill (7-r) i.val).1) (ordinary i) (wild i) a = true)
    (check : checkedUnits bill (billWeight 2) ceiling = true) :
    joined 2 ≤ (ceiling : ℚ) / 10^9 := by
  have price (i : Fin 3) : TerminalPrice 3 (p i 0) Lthree := by
    rw [base i]
    exact terminalPrice_three_grouped
  refine load_of_checkedUnits grid settings3 2 (by decide) (joined 2) le_rfl
    (fun _ => 0) Lthree p firstSource_three_zero terminalSource_three_explicit
    price step bill ceiling ?_ check
  intro i
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [firstNumerator, mul_zero, sum_const_zero, zero_mul, Nat.zero_le]
  · intro a ha ha6
    exact source3 i ⟨7-a-1, by omega⟩
  · intro a ha ha6
    have h := charges i a ha (by omega)
    rw [ticketCharge, if_neg (show a ≠ 0 by omega), if_neg (show a ≠ 7 by omega),
      decide_eq_true_eq, show ticketPrice (Event.width i) (7-a) 3 (p i (a-1)) =
        recordPrice (Event.width i) (7-a) 3 (p i (a-1)) from
          funext (ticketPrice_eq _ _ _ _)] at h
    have bound := interiorNumerator_prefix (Event.width i) (7-a) 3 (p i (a-1)) _
      (ordinary i (7-a-1)) (wild i (7-a-1)) (prefixes i (7-a-1) (by omega))
    exact (Nat.mul_le_mul_right _ bound).trans h
  · have h := charges i 7 (by decide) (by decide)
    rw [ticketCharge, if_neg (show (7:ℕ) ≠ 0 by decide), if_pos rfl,
      decide_eq_true_eq, ticketRoot_eq] at h
    exact h

#print axioms joined_three_of_charges

/-- Prefix amounts observe a fee only on legal marked windows. -/
theorem prefixAmount_congr (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ)
    (f g : Window → ℕ) (same : ∀ w, domain q w → f w = g w) :
    prefixAmount q ordinary wild f = prefixAmount q ordinary wild g := by
  unfold prefixAmount
  rw [← sum_allMarked_amountAt, ← sum_allMarked_amountAt]
  refine sum_congr rfl fun s hs => ?_
  have hw : domain q (Paired.Duty.start s) := by
    obtain ⟨hv, h1, h2, h3, hx, hy, hz⟩ :=
      (mem_image_start q _).mp (mem_image_of_mem Paired.Duty.start hs)
    exact ⟨hv, by omega, by omega, by omega, hx, hy, hz⟩
  let w := Paired.Duty.start s
  let n := ordinary w + wild w.k
  change (if n == 0 then 0 else n * f w) = (if n == 0 then 0 else n * g w)
  rw [same w hw]

def threeInterior (u : ℕ) (w : Window) :=
  _root_.Uniform2754.LightCost.sumTo (threeCost u 6 w false false) 4

theorem threeInterior_eq (u : ℕ) (w : Window) (hw : domain 3 w) :
    threeInterior u w = ticketPrice u 6 3 (groupMenu Lcap) w := by
  rw [threeInterior, lightSumTo_eq, ticketPrice_eq, recordPrice_eq, slicedPass]
  exact sum_congr rfl fun n _ => threeCost_eq u 6 w false false n hw

theorem ticketCharge_three_one (u : ℕ) (p : ℕ → Menu) (base : p 0 = groupMenu Lcap)
    (x : ℕ → ℕ × ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ)
    (bound : prefixAmount 3 (ordinary 5) (wild 5) (threeInterior u) * (x 1).2 ≤
      (x 1).1 * (2^192 * advanceUnit u 6 3 (H 3))) :
    ticketCharge u 3 (fun _ => 0) p x ordinary wild 1 = true := by
  rw [prefixAmount_congr 3 (ordinary 5) (wild 5) _ _ (threeInterior_eq u), ← base] at bound
  rw [ticketCharge, if_neg (show (1:ℕ) ≠ 0 by decide),
    if_neg (show (1:ℕ) ≠ 7 by decide), decide_eq_true_eq]
  exact bound

#print axioms ticketCharge_three_one
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
