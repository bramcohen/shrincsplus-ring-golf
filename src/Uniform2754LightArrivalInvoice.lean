import Uniform2754LightArrivalCaps
import Uniform2754LightArrivalRoot
import Uniform2754LightCapTotal

/-! UNTESTED. Index the tables in ticket order, from one to six.
The first table serves the root hits instead of a full menu. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

abbrev Arrivals := Fin 3 → ℕ → Window → ℕ → ℕ → ℕ

structure ArrivalInvoice (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) : Prop where
  tiles : ∀ b, 1 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) k x = true
  last : ∀ k ≤ t.val+1, FitMenu.capSlice (t.val+1) (4000 * 2^144) (F.base i 0)
    (fun h w => F.last h w * H (t.val+1)) (tags i 0) k = true
  next : ∀ m < 5, ∀ k ≤ t.val+1,
    FitMenu.tableCapSlice (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
      (FitMenu.cached (F.base i) (tags i) m) (T i (7-(m+1))) (tags i (m+1)) k = true
  root : FitMenu.tableRootCaps (Event.width i) (t.val+1) (F.base i 6)
    (FitMenu.cached (F.base i) (tags i) 5) (T i 1) (hits i) = true

theorem ArrivalInvoice.slices {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (ok : F.ArrivalInvoice t tags hits T i) (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 6) :
    ∀ k ≤ t.val+1, FitMenu.arrivalSlice (Event.width i) b (t.val+1) (T i b) k = true :=
  fun k hk => FitMenu.arrivalSlice_of_tiles _ _ _ _ _ (ok.tiles b lo hi k hk)

theorem ArrivalInvoice.compact {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (ok : F.ArrivalInvoice t tags hits T i) : F.CompactCaps t tags hits i := by
  refine ⟨⟨ok.last, ?_⟩, FitMenu.rootCaps_of_table (ok.slices 1 le_rfl (by decide)) ok.root⟩
  intro m hm
  exact FitMenu.capSlices_of_table (ok.slices (7-(m+1)) (by omega) (by omega)) (ok.next m hm)

#print axioms ArrivalInvoice.compact
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
