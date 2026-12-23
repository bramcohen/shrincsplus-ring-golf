import Uniform2754LightFirstRecord
import Uniform2754LightInteriorRecord
import Uniform2754LightRootRecord
import Uniform2754LightChainTerminal
import Uniform2754LightRecordLoad

/-! UNTESTED. The first ticket uses the first source. Six interior
tickets and the root share the terminal chain. Only the integer
record comparisons depend on the proposed rational ticket bounds. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000

structure TicketRecords (D : Books) (i : Fin 3) (q e t : ℕ)
    (L : Window → ℕ) (p : ℕ → Menu) (x : ℕ → ℕ × ℕ) : Prop where
  first : firstNumerator ((allMarked q).image Paired.Duty.start) (firstCount D i q e t) L *
    (x 0).2 ≤ (x 0).1 * 2^(192+144)
  stored : ∀ a, 1 ≤ a → a ≤ 6 →
    let v := Reuse.prescribed D (Event.width i) q e t (7-a-1)
    Stored q v (encodeYoung q v)
  interior : ∀ a, 1 ≤ a → a ≤ 6 →
    interiorNumerator (Event.width i) (7-a) q (p (a-1))
      (Reuse.prescribed D (Event.width i) q e t (7-a-1)) * (x a).2 ≤
        (x a).1 * (2^192 * advanceUnit (Event.width i) (7-a) q (H q))
  root : rootNumerator (Event.width i) q (p 6) * (x 7).2 ≤
    (x 7).1 * ((Event.width i)^q * advanceUnit (Event.width i) 0 q (H q))

theorem load_of_ticketRecords (D : Books) (cuts : Thresholds) (t : Fin 28)
    (ht : 2 < t.val+1) (M : ℚ) (hM : M ≤ ∑ a ∈ range 8, Reuse.Later.subtotal D cuts t a)
    (L : Window → ℕ) (Z : Bool → Window → ℕ) (p : Fin 3 → ℕ → Menu)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (x : Fin 3 → ℕ → ℕ × ℕ) (pos : ∀ i, ∀ a < 8, 0 < (x i a).2)
    (records : ∀ i, TicketRecords D i (t.val+1) (cuts i t).1 (cuts i t).2 L (p i) (x i))
    (units : ℕ → ℕ → ℕ) (ceiling : ℕ)
    (rows : ∀ i : Fin 3, ∀ a < 8,
      (Load.commonPrice i t * Load.unitCap i * 10^6) * Uniform2754.LightRecordCases.recordBound x i a ≤
        (units (7-a) i.val : ℚ) / 10^15)
    (budget : ((List.range 24).map fun j => units (j/3) (j%3)).sum ≤ ceiling * 10^6) :
    M ≤ (ceiling : ℚ) / 10^9 := by
  have width (i : Fin 3) : Event.width i ≤ 64 := by fin_cases i <;> decide
  have hq : t.val+1 ≤ 28 := by omega
  refine load_le_ceiling D cuts t ht M hM x ?_ ?_ ?_ units ceiling rows budget
  · intro i
    exact firstTicket_record D i _ (cuts i t).1 (cuts i t).2 L first (x i 0)
      (pos i 0 (by decide)) (records i).first
  · intro i a ha ha6
    exact interiorTicket_record D i _ (cuts i t).1 (cuts i t).2 a ha ha6 (p i (a-1))
      (width i) hq ((records i).stored a ha ha6)
      (chain_of_terminal (i := i) (p := p i) terminal (price i) (step i) (a-1) (by omega))
      (x i a) (pos i a (by omega)) ((records i).interior a ha ha6)
  · intro i
    exact rootTicket_record D i _ (cuts i t).1 (cuts i t).2 (p i 6) (width i) hq
      (chain_of_terminal (i := i) (p := p i) terminal (price i) (step i) 6 (by decide))
      (x i 7) (pos i 7 (by decide)) (records i).root

#print axioms load_of_ticketRecords

open _root_.Uniform2754.LightRecordCeiling

/-- Compute the three charge weights from the public load data.
The 24-row check only indexes the first three entries. -/
def billWeight (t : Fin 28) (j : ℕ) : ℕ × ℕ :=
  if h : j < 3 then
    let i : Fin 3 := ⟨j, h⟩
    let r := Load.commonPrice i t * Load.unitCap i * 10^6
    (r.num.toNat, r.den)
  else (0, 1)

theorem billWeight_eq (t : Fin 28) (i : Fin 3) :
    Load.commonPrice i t * Load.unitCap i * 10^6 =
      ((billWeight t i.val).1 : ℚ) / (billWeight t i.val).2 := by
  let r := Load.commonPrice i t * Load.unitCap i * 10^6
  have price : 0 ≤ Load.commonPrice i t := by
    unfold Load.commonPrice Load.common
    positivity
  have nn : 0 ≤ r := mul_nonneg (mul_nonneg price (Load.capPos i)) (by positivity)
  have cast : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)
  rw [billWeight, dif_pos i.isLt]
  change r = (r.num.toNat : ℚ) / r.den
  rw [cast, Rat.num_div_den]

#print axioms billWeight_eq

/-- The same checked bill supplies the ticket denominators, all 24
weighted inequalities, and the total budget in the opposite stage order. -/
theorem load_of_checkedUnits (D : Books) (cuts : Thresholds) (t : Fin 28)
    (ht : 2 < t.val+1) (M : ℚ) (hM : M ≤ ∑ a ∈ range 8, Reuse.Later.subtotal D cuts t a)
    (L : Window → ℕ) (Z : Bool → Window → ℕ) (p : Fin 3 → ℕ → Menu)
    (first : FirstSource (t.val+1) L) (terminal : TerminalSource (t.val+1) Z)
    (price : ∀ i, TerminalPrice (t.val+1) (p i 0) Z)
    (step : ∀ i, ∀ m < 6, Stage (Event.width i) (7-(m+1)) (t.val+1) (p i (m+1)) (p i m))
    (bill : ℕ → ℕ → (ℕ × ℕ) × ℕ) (ceiling : ℕ)
    (records : ∀ i, TicketRecords D i (t.val+1) (cuts i t).1 (cuts i t).2 L (p i)
      (fun a => (bill (7-a) i.val).1))
    (check : checkedUnits bill (billWeight t) ceiling = true) :
    M ≤ (ceiling : ℚ) / 10^9 := by
  obtain ⟨rows, budget⟩ := checkedUnits_sound bill (billWeight t) ceiling check
  refine load_of_ticketRecords D cuts t ht M hM L Z p first terminal price step
    (fun i a => (bill (7-a) i.val).1) (checkedUnits_pos check) records
    (fun b i => (bill b i).2) ceiling ?_ budget
  intro i a ha
  rw [billWeight_eq t i]
  exact rows i a ha

#print axioms load_of_checkedUnits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
