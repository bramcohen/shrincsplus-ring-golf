import Uniform2754LightArrivalTail
import Uniform2754LightSharedUpperTotal
import Uniform2754LightArrivalUnits

/-! UNTESTED. The first four transitions use full rows. The fifth
and sixth use only the fields needed by the final two tickets. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

structure ArrivalShared (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) : Prop where
  slices : ∀ b, 1 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1,
    FitMenu.arrivalSlice (Event.width i) b (t.val+1) (T i b) k = true
  last : ∀ k ≤ t.val+1, FitMenu.capSlice (t.val+1) (4000 * 2^144) (F.base i 0)
    (fun h w => F.last h w * H (t.val+1)) (tags i 0) k = true
  next : ∀ m < 4, ∀ k ≤ t.val+1,
    FitMenu.tableCapSlice (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
      (FitMenu.cached (F.base i) (tags i) m) (T i (7-(m+1))) (tags i (m+1)) k = true
  tail : FitMenu.arrivalTail (Event.width i) (t.val+1) (F.base i 5)
    (FitMenu.cached (F.base i) (tags i) 4) (T i 2) (slots i) (extra i) = true
  root : FitMenu.tableRootCaps (Event.width i) (t.val+1) (F.base i 6)
    (FitMenu.twoTagMenu (F.base i 5) (slots i)) (T i 1) (hits i) = true

theorem ArrivalShared.upper {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (ok : F.ArrivalShared t tags slots extra hits T i) :
    F.SharedUpper t tags slots extra hits i := by
  obtain ⟨core, more⟩ := FitMenu.arrivalTail_sound (ok.slices 2 (by decide) (by decide)) ok.tail
  refine ⟨⟨ok.last, ?_⟩, core, more,
    FitMenu.rootCaps_of_table (ok.slices 1 le_rfl (by decide)) ok.root⟩
  intro m hm
  exact FitMenu.capSlices_of_table (ok.slices (7-(m+1)) (by omega) (by omega)) (ok.next m hm)

#print axioms ArrivalShared.upper
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
