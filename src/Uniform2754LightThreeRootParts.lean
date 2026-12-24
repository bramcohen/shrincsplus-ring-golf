import Uniform2754LightRootParts
import Uniform2754LightThreeRootRow

/-! UNTESTED. The load-three analog of `markedRootCheck_of_split`: `rootSparse u p = rootSparseQ u 3 p`, the
split row test `rootRowSplit` compares one weighted sum of supplied bounds `c l` (`l = 0..3`), and
`rootRow_of_split` recovers `rootRow` from it and the bound checks `rootTermsOk`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem rootSparse_eq_Q (u : ℕ) (p : Menu) : rootSparse u p = rootSparseQ u 3 p := rfl

def rootRowSplit (u : ℕ) (c : ℕ → ℕ) (i : Fin 3) (a : ℕ) : Bool :=
  rowOk (_root_.Uniform2754.LightCost.sumTo c 4, u^3 * advanceUnit u 0 3 (H 3))
    (billWeight 2 i.val) (stagePair 0) a

theorem rootRow_of_split (u : ℕ) (hits : ℕ → ℕ) (bm : Menu) (i : Fin 3) (c : ℕ → ℕ) (a : ℕ)
    (terms : rootTermsOk u 3 (rootMenu bm hits) c = true)
    (ok : rootRowSplit u c i a = true) :
    rootRow u hits bm i a = true := by
  unfold rootRow
  rw [rootSparse_eq_Q]
  refine rowOk_mono (rootSparseQ u 3 (rootMenu bm hits), u^3 * advanceUnit u 0 3 (H 3))
    (_root_.Uniform2754.LightCost.sumTo c 4, u^3 * advanceUnit u 0 3 (H 3))
    (billWeight 2 i.val) (stagePair 0) a
    (rootSparseQ_le_split u 3 (rootMenu bm hits) c terms) rfl ?_
  exact ok

theorem threeCharge_zero_of_split (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base) (i : Fin 3)
    (c : ℕ → ℕ) (a : ℕ)
    (terms : rootTermsOk (Event.width i) 3 (rootMenu ((three base).base i 6) (D.hits i)) c = true)
    (ok : rootRowSplit (Event.width i) c i a = true) :
    rowOk (threeCharge base D 0 i) (billWeight 2 i.val) (stagePair 0) a = true :=
  threeCharge_zero_row base D i a (rootRow_of_split _ _ _ i c a terms ok)

#print axioms rootRow_of_split
#print axioms threeCharge_zero_of_split
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
