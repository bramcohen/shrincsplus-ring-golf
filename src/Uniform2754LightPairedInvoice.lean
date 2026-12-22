import Uniform2754LightPairedTile
import Uniform2754LightRootPartial
import Uniform2754LightLimitedTotal

/-! UNTESTED. Certify one width using count tiles and the six
continuation tables. Only the final transition fixes the second label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

abbrev Continuations := ℕ → Bool → FitMenu.WeightTable

structure PairedInvoice (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (V : Continuations) : Prop where
  reduced : ∀ b, 1 ≤ b → b ≤ 2 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.limitedArrivalTile (Event.width i) b (t.val+1) (FitMenu.tailLimit b) (T i b) k x = true
  full : ∀ b, 3 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) k x = true
  last : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, FitMenu.capTile (t.val+1) (4000 * 2^144)
    (F.base i 0) (fun h w => F.last h w * H (t.val+1)) (tags i 0) k x = true
  weights : ∀ m < 5, ∀ h, FitMenu.WeightValid (Event.width i) (7-(m+1)) (t.val+1)
    (FitMenu.cached (F.base i) (tags i) m) h true (V (7-(m+1)) h)
  next : ∀ m < 4, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.pairedCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
      (T i (7-(m+1))) (V (7-(m+1))) (tags i (m+1)) k x = true
  tail : FitMenu.pairedTail (Event.width i) (t.val+1) (F.base i 5)
    (T i 2) (V 2) (slots i) (extra i) = true
  finalWeights : ∀ h, FitMenu.WeightRoot (Event.width i) 1 (t.val+1)
    (FitMenu.twoTagMenu (F.base i 5) (slots i)) h true (V 1 h)
  root : FitMenu.pairedRootCaps (Event.width i) (t.val+1) (F.base i 6) (T i 1) (V 1) (hits i) = true

theorem PairedInvoice.limited {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3} {V : Continuations}
    (ok : F.PairedInvoice t tags slots extra hits T i V) :
    F.LimitedInvoice t tags slots extra hits T i := by
  refine ⟨ok.reduced, ?_, ?_, ?_, ?_, ?_⟩
  · intro b lo hi k hk
    exact FitMenu.arrivalSlice_of_tiles _ _ _ _ k (ok.full b lo hi k hk)
  · intro k hk
    exact FitMenu.capSlice_of_tiles _ _ _ _ _ k (ok.last k hk)
  · intro m hm
    exact FitMenu.tableCaps_of_weightTiles (ok.weights m (by omega)) (ok.next m hm)
  · exact FitMenu.arrivalTail_of_partial (ok.weights 4 (by decide)) ok.tail
  · exact FitMenu.tableRootCaps_of_partial ok.finalWeights ok.root

#print axioms PairedInvoice.limited
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
