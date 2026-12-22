import Uniform2754LightMarkedStep
import Uniform2754LightMarkedTiles
import Uniform2754LightFittedLoad

/-! UNTESTED. Tile checks do not unfold the original chain. Only the
selected width is needed, and the last complete cache ends at 5-b. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

structure MarkedWitness (F : FittedLoad) (t : Fin 28) (i : Fin 3) (b cap : ℕ) where
  tags : ℕ → ℕ → ℕ
  data : ℕ → ℕ
  v : ℕ → ℕ → ℕ
  prev : b < 6 → FitMenu.CacheThrough (Event.width i) (t.val+1) (F.base i) F.last tags (5-b)
  checked : checkMarkedTags (FitMenu.probeMenu (Event.width i) (t.val+1)
    (F.base i) F.last tags (6-b)) data = true
  tiles : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    prefixTile (t.val+1) ((F.inputs t).ordinary i (b-1)) ((F.inputs t).wild i (b-1))
      (FitMenu.sparsePass (Event.width i) b (t.val+1)
        (markedMenu (F.base i (6-b)) data) false false) k x ≤ v k x
  units : rowOk (tileTotal (t.val+1) v, 2^192 * advanceUnit (Event.width i) b (t.val+1) (H (t.val+1)))
    (billWeight t i.val) (stagePair b) cap = true

theorem MarkedWitness.bound {F : FittedLoad} {t : Fin 28} {i : Fin 3} {b cap : ℕ}
    (w : F.MarkedWitness t i b cap) (lo : 0 < b) (hi : b < 7) :
    ((F.inputs t).bill t b i.val).2 ≤ cap := by
  refine TicketInputs.bill_le_marked _ t i b lo hi (F.base i (6-b)) w.data w.v cap
    ?_ ?_ w.tiles w.units
  · intro g _ j hj
    exact FitMenu.chain_base (Event.width i) (t.val+1) (F.base i) F.last (6-b) g j hj
  · have saved : 0 < 6-b → FitMenu.CacheThrough (Event.width i) (t.val+1)
        (F.base i) F.last w.tags (6-b-1) := by
      intro hb
      rw [show 6-b-1=5-b by omega]
      exact w.prev (by omega)
    have checked := w.checked
    rw [FitMenu.probeMenu_eq _ _ _ _ _ _ saved] at checked
    exact checked

#print axioms MarkedWitness.bound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
