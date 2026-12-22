import Uniform2754LightCapBill
import Uniform2754LightRootCapCheck
import Uniform2754LightCompactTotal

/-! UNTESTED. The same compact units used for exact caches can be
upper estimates. No fitted tag has to be computed by division. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

structure CompactCaps (F : FittedLoad) (t : Fin 28) (tags : Tags) (hits : Fin 3 → ℕ → ℕ)
    (i : Fin 3) : Prop where
  saved : FitMenu.CapsThrough (Event.width i) (t.val+1) (F.base i) F.last (tags i) 5
  root : FitMenu.checkRootCaps (Event.width i) (t.val+1) (F.base i 6)
    (FitMenu.cached (F.base i) (tags i) 5) (hits i) = true

theorem CompactCaps.row {F : FittedLoad} {t : Fin 28} {tags : Tags} {hits : Fin 3 → ℕ → ℕ}
    {i : Fin 3} (ok : F.CompactCaps t tags hits i) (b : ℕ) :
    ((F.inputs t).bill t b i.val).2 ≤ F.compactUnits t tags hits b i := by
  unfold compactUnits
  split
  · subst b
    have num := FitMenu.root_le_of_caps (Event.width i) (t.val+1) (F.base i) F.last
      _ (hits i) (ok.saved.bound 5 le_rfl) ok.root
    simp only [TicketInputs.bill, autoBill, rootUnits]
    apply FitMenu.unit_mono
    rw [TicketInputs.ratio, dif_pos i.isLt]
    exact ⟨num, rfl⟩
  · rename_i nz
    apply bill_le_caps
    intro _
    exact ⟨ok.saved.last, fun m hm => ok.saved.next m (by omega)⟩

theorem total_le_compact (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (hits : Fin 3 → ℕ → ℕ) (ok : ∀ i, F.CompactCaps t tags hits i) :
    (F.inputs t).total t ≤ ((List.range 24).map fun j =>
      F.compactUnits t tags hits (j/3) ⟨j%3, Nat.mod_lt _ (by decide)⟩).sum := by
  unfold TicketInputs.total
  generalize List.range 24 = xs
  induction xs with
  | nil => exact le_rfl
  | cons j xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add ((ok ⟨j%3, Nat.mod_lt _ (by decide)⟩).row (j/3)) ih

#print axioms total_le_compact
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
