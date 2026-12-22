import Uniform2754LightThreeRowsTotal
import Uniform2754LightThreeUnitsFive
import Uniform2754LightUpperTicket

/-! UNTESTED. Load-three total bound through upper tickets. Rows 1..5 are bounded by `bill_le_upperTicket`
(any upper menu for the previous fitted menu plus 96 marked caps), row 6 by `bill_six_le_upperTicket` (only
marked terminal caps), row 0 is a supplied bound on the bill, row 7 is zero. Every row bound is the computable
`upperTicket` of marked hits. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace FittedLoad

theorem threeUnits_eq_bill (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S) (b : ℕ) (hb : b < 7) (i : Fin 3) :
    threeUnits base b i = (((three base).inputs 2).bill 2 b i.val).2 := by
  unfold threeUnits
  by_cases h6 : b = 6
  · subst h6
    rw [if_neg (by decide), if_pos rfl]
    simp only [TicketInputs.bill, autoBill, threeRatioSix_eq base i (neutral i)]
  · rw [if_neg (by omega), if_neg h6, reducedThree_eq base neutral]

def upperRow (base : Fin 3 → ℕ → Menu) (data : Fin 3 → ℕ → ℕ → ℕ) (R0 : Fin 3 → ℕ)
    (b : ℕ) (i : Fin 3) : ℕ :=
  if b = 0 then R0 i else if b < 7 then (three base).upperTicket 2 b i (data i b) else 0

theorem threeTotal_le_upper (base : Fin 3 → ℕ → Menu)
    (neutral : ∀ i, ∀ g, ∀ j < 4, base i 0 g j = S)
    (data : Fin 3 → ℕ → ℕ → ℕ) (upper : Fin 3 → ℕ → Menu) (R0 : Fin 3 → ℕ)
    (row0 : ∀ i, (((three base).inputs 2).bill 2 0 i.val).2 ≤ R0 i)
    (prev : ∀ i, ∀ b, 0 < b → b < 6 →
      ∀ g j, ((three base).inputs 2).menus i (5-b) g j ≤ upper i b g j)
    (ok : ∀ i, ∀ b, 0 < b → b < 6 →
      FitMenu.checkMarkedCaps ((2 : Fin 28).val+1)
        (1000 * advanceUnit (Event.width i) (b+1) ((2 : Fin 28).val+1) 1) (((three base).base i) (6-b))
        (fun h w => 999 * FitMenu.sparsePass (Event.width i) (b+1) ((2 : Fin 28).val+1)
          (upper i b) h true w) (data i b) = true)
    (ok6 : ∀ i, FitMenu.checkMarkedCaps ((2 : Fin 28).val+1) (4000 * 2^144) (((three base).base i) 0)
      (fun h w => (three base).last h w * H ((2 : Fin 28).val+1)) (data i 6) = true) :
    ((three base).inputs 2).total 2 ≤
      ((List.range 24).map fun j =>
        upperRow base data R0 (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  refine threeTotal_le base neutral (upperRow base data R0) fun b hb i => ?_
  by_cases h7 : b = 7
  · subst h7
    unfold threeUnits
    rw [if_pos rfl]
    exact Nat.zero_le _
  rw [threeUnits_eq_bill base neutral b (by omega) i]
  unfold upperRow
  by_cases h0 : b = 0
  · subst h0
    rw [if_pos rfl]
    exact row0 i
  · rw [if_neg h0, if_pos (by omega)]
    by_cases h6 : b = 6
    · subst h6
      exact bill_six_le_upperTicket (three base) 2 i (data i 6) (ok6 i)
    · exact bill_le_upperTicket (three base) 2 b i (by omega) (by omega) (upper i b) (data i b)
        (prev i b (by omega) (by omega)) (ok i b (by omega) (by omega))

#print axioms threeUnits_eq_bill
#print axioms threeTotal_le_upper
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
