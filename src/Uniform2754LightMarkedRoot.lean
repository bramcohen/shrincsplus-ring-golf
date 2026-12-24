import Uniform2754LightMarkedAllocation
import Uniform2754LightSparsePass

/-! UNTESTED. The root row (`b = 0`) of `markedRowCheck` for any load `t`: `rootSparseQ u q p` is the ticket
root through `sparsePass u 0 q p false false`, `markedRootCheck` is the single-width test for a supplied ceiling
using only the base row six, the hits and the allocation, and `markedRowCheck_zero` gives the row for every
arrival table pair `T W`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def rootSparseQ (u q : ℕ) (p : Menu) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun l => q.choose l * ((u-1)^(q-l) *
    FitMenu.sparsePass u 0 q p false false (Paired.Duty.start (Reuse.origin l)))) (q+1)

theorem ticketRoot_eq_sparseQ (u q : ℕ) (p : Menu) : ticketRoot u q p = rootSparseQ u q p := by
  have h := FitMenu.sparsePass_ticket u 0 q p
  unfold rootSparseQ
  rw [h]
  rfl

def markedRootCheck (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3) (a : ℕ) : Bool :=
  let u := Event.width i
  let q := t.val+1
  rowOk (rootSparseQ u q (rootMenu (F.base i 6) (hits i)), u^q * advanceUnit u 0 q (H q))
    (billWeight t i.val) (stagePair 0) a

theorem markedRowCheck_zero (F : FittedLoad) (t : Fin 28) (hits : Fin 3 → ℕ → ℕ) (T W : Arrivals)
    (i : Fin 3) (a : ℕ) (ok : F.markedRootCheck t hits i a = true) :
    F.markedRowCheck t hits T W 0 i a = true := by
  unfold markedRowCheck markedCharge
  simp only [if_pos rfl, ↓reduceIte]
  rw [ticketRoot_eq_sparseQ]
  exact ok

#print axioms ticketRoot_eq_sparseQ
#print axioms markedRowCheck_zero
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
