import Uniform2754LightMarkedInvoice

/-! UNTESTED. Once the ticket tables are supplied, no charge calculation reads a cached continuation menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def markedCharge (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ)
    (T W : Arrivals) (b : ℕ) (i : Fin 3) : ℕ × ℕ :=
  let u := Event.width i
  let q := t.val+1
  let A := F.inputs t
  if b = 0 then (ticketRoot u q (rootMenu (F.base i 6) (hits i)), u^q * advanceUnit u 0 q (H q))
  else if b = 7 then (prefixAmount q (A.ordinary i 6) (A.wild i 6) F.first, 2^(192+144))
  else (FitMenu.pairedAmount u b q (T i b) (W i b) (A.ordinary i (b-1)) (A.wild i (b-1)),
    2^192 * advanceUnit u b q (H q))

theorem markedUnits_charge (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T W : Arrivals) (b : ℕ) (hb : b < 8) (i : Fin 3) :
    F.markedUnits t tags slots extra hits T W b i =
      leastUnit (F.markedCharge t hits T W b i) (billWeight t i.val) (stagePair b) := by
  by_cases root : b = 0
  · subst b
    simp only [markedUnits, if_neg (by decide : ¬ (1 ≤ (0 : ℕ) ∧ 0 ≤ 6)),
      sharedUnits, if_neg (by decide : ¬ (0 : ℕ) = 1), compactUnits, if_pos rfl,
      rootUnits, markedCharge]
  by_cases first : b = 7
  · subst b
    simp only [markedUnits, if_neg (by decide : ¬ (1 ≤ (7 : ℕ) ∧ 7 ≤ 6)),
      sharedUnits, if_neg (by decide : ¬ (7 : ℕ) = 1), compactUnits, if_neg root,
      TicketInputs.bill, autoBill, TicketInputs.ratio, dif_pos i.isLt, ticketRatio,
      markedCharge, if_pos rfl]
    <;> rfl
  simp only [markedUnits, if_pos (show 1 ≤ b ∧ b ≤ 6 by omega), markedCharge, if_neg root, if_neg first]
  unfold markedInputs
  split <;> rfl

#print axioms markedUnits_charge
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
