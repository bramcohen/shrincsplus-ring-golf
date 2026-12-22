import Uniform2754LightFillCaps
import Uniform2754LightArrivalShared

/-! UNTESTED. The proof fills unused pairs for the existing interface.
Only the first two tickets need the reduced arrival layout. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def fillTail (t : Fin 28) (T : Arrivals) : Arrivals :=
  fun i b => if b ≤ 2 then
    FitMenu.fillArrival (Event.width i) b (t.val+1) (FitMenu.tailLimit b) (T i b)
  else T i b

structure LimitedInvoice (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) : Prop where
  reduced : ∀ b, 1 ≤ b → b ≤ 2 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
    FitMenu.limitedArrivalTile (Event.width i) b (t.val+1) (FitMenu.tailLimit b) (T i b) k x = true
  slices : ∀ b, 3 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1,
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

theorem LimitedInvoice.complete {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (ok : F.LimitedInvoice t tags slots extra hits T i) :
    F.ArrivalShared t tags slots extra hits (fillTail t T) i := by
  refine ⟨?_, ok.last, ?_, ?_, ?_⟩
  · intro b lo hi
    by_cases small : b ≤ 2
    · simp only [fillTail, if_pos small]
      exact FitMenu.arrivalSlice_of_limited (ok.reduced b lo small)
    · simp only [fillTail, if_neg small]
      exact ok.slices b (by omega) hi
  · intro m hm k hk
    simp only [fillTail, if_neg (show ¬ 7-(m+1) ≤ 2 by omega)]
    exact ok.next m hm k hk
  · exact FitMenu.arrivalTail_fill ok.tail
  · exact FitMenu.rootCaps_fill ok.root

#print axioms LimitedInvoice.complete
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
