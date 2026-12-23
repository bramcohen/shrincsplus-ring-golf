import Uniform2754LightSharedCaps
import Uniform2754LightTwoRootCaps
import Uniform2754LightSharedTotal
import Uniform2754LightCapBill

/-! UNTESTED. Each width uses five full cap rows, then 144 fields
for the shared menu and 24 for the root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

structure SharedUpper (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (i : Fin 3) : Prop where
  saved : FitMenu.CapsThrough (Event.width i) (t.val+1) (F.base i) F.last (tags i) 4
  core : FitMenu.checkTwoCaps (Event.width i) (t.val+1)
    (F.base i 5) (FitMenu.cached (F.base i) (tags i) 4) (slots i) = true
  more : FitMenu.checkExtraCaps (Event.width i) (t.val+1)
    (F.base i 5) (FitMenu.cached (F.base i) (tags i) 4) (extra i) = true
  root : FitMenu.checkRootCaps (Event.width i) (t.val+1)
    (F.base i 6) (FitMenu.twoTagMenu (F.base i 5) (slots i)) (hits i) = true

theorem SharedUpper.row {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {i : Fin 3}
    (ok : F.SharedUpper t tags slots extra hits i) (b : ℕ) :
    ((F.inputs t).bill t b i.val).2 ≤ F.sharedUnits t tags slots extra hits b i := by
  have prev := ok.saved.bound 4 le_rfl
  unfold sharedUnits
  split
  · subst b
    have upper := FitMenu.shared_upper prev ok.core ok.more
    have step : FitMenu.advanceMenu (Event.width i) 2 (t.val+1) (F.base i 5)
        (FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 4) =
        FitMenu.chain (Event.width i) (t.val+1) (F.base i) F.last 5 :=
      FitMenu.advanceMenu_eq _ _ 4 _ _
    rw [step] at upper
    simp only [TicketInputs.bill, autoBill, sharedInputs]
    apply FitMenu.unit_mono
    simp only [TicketInputs.ratio, dif_pos i.isLt, ticketRatio,
      if_neg (by decide : (1 : ℕ) ≠ 7), if_neg (by decide : (1 : ℕ) ≠ 0)]
    exact ⟨upper.amount _ _ _ _ _, trivial⟩
  · rename_i one
    unfold compactUnits
    split
    · subst b
      have num := FitMenu.root_le_two_caps (Event.width i) (t.val+1) (F.base i)
        F.last _ (slots i) (hits i) prev ok.core ok.root
      simp only [TicketInputs.bill, autoBill, rootUnits]
      apply FitMenu.unit_mono
      rw [TicketInputs.ratio, dif_pos i.isLt]
      exact ⟨num, rfl⟩
    · rename_i nz
      apply bill_le_caps
      intro _
      exact ⟨ok.saved.last, fun m hm => ok.saved.next m (by omega)⟩

theorem total_le_shared (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (ok : ∀ i, F.SharedUpper t tags slots extra hits i) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.sharedUnits t tags slots extra hits (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  unfold TicketInputs.total
  generalize List.range 24 = xs
  induction xs with
  | nil => exact le_rfl
  | cons j xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add ((ok ⟨j%3, Nat.mod_lt _ (by decide)⟩).row (j/3)) ih

#print axioms total_le_shared
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
