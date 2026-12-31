import Uniform2754LightJoinedSplit
import Uniform2754LightTicketPrice

/-! UNTESTED. Above load nineteen the joined invoice keeps measured
costs. Use the supplied thresholds throughout, including the flight
bound. The first six prefix columns also establish storage readiness. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open _root_.Uniform2754.LightRecordCeiling
open PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem joined_large (t : Fin 28) (lo : 19 ≤ t.val) : joined t = measured t := by
  obtain ⟨v, hv⟩ := t
  change 19 ≤ v at lo
  interval_cases v <;> rfl

theorem joined_large_of_charges (t : Fin 28) (lo : 19 ≤ t.val) (cuts : Thresholds)
    (ok : Reuse.Check grid cuts t)
    (L : Window → ℕ) (Z : Bool → Window → ℕ) (p : Fin 3 → ℕ → Menu)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (ordinary : Fin 3 → ℕ → Window → ℕ) (wild : Fin 3 → ℕ → ℕ → ℕ)
    (prefixes : ∀ i : Fin 3, ∀ j ≤ 6, ∀ k ≤ t.val+1, prefixSlice (t.val+1) k
      (Reuse.prescribed grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2 j)
      (ordinary i j) (wild i j) = true)
    (fits : ∀ (i : Fin 3) (j : Fin 6), ∀ k ≤ t.val+1, fitsColumn (t.val+1)
      (fun r x y z a b c => ordinary i j.val ⟨r,x,y,z,a,b,c⟩ + wild i j.val r) k = true)
    (charges : ∀ i : Fin 3, ∀ a < 8, ticketCharge (Event.width i) (t.val+1) L (p i)
      (fun r => (bill (7-r) i.val).1) (ordinary i) (wild i) a = true)
    (check : checkedUnits bill (billWeight t) ceiling = true) :
    joined t ≤ (ceiling : ℚ) / 10^9 := by
  have ready := ready_of_prefix grid cuts t (fun i j => ordinary i j.val)
    (fun i j => wild i j.val) (fun i j => prefixes i j.val (by omega)) fits
  have upper := Reuse.Later.entire grid cuts t (flightUpper grid validated cuts t ok ready)
  rw [joined_large t lo]
  refine load_of_checkedUnits grid cuts t (by omega) (measured t) upper
    L Z p first terminal price step bill ceiling ?_ check
  intro i
  exact TicketRecords.of_charges grid cuts t ready i L (p i)
    (fun r => (bill (7-r) i.val).1) (ordinary i) (wild i) (prefixes i) (charges i)

#print axioms joined_large_of_charges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
