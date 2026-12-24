import Uniform2754LightThreePaid
import Uniform2754LightSparsePass

/-! UNTESTED. The root row (`b = 0`) of load three through `sparsePass`. `rootSparse u p` is the ticket root
written with `sparsePass u 0 3 p false false`; `rootRow u hits bm i a` is the single-width test for a supplied
ceiling `a` on the menu `rootMenu bm hits` (no chain data), and `threeCharge_zero_row` gives the `b = 0` row of
`three_paid` from it, with `bm = ((three base).base i) 6` and the stored hits. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def rootSparse (u : ℕ) (p : Menu) : ℕ :=
  _root_.Uniform2754.LightCost.sumTo (fun l => (3).choose l * ((u-1)^(3-l) *
    FitMenu.sparsePass u 0 3 p false false (Paired.Duty.start (Reuse.origin l)))) 4

theorem ticketRoot_eq_sparse (u : ℕ) (p : Menu) : ticketRoot u 3 p = rootSparse u p := by
  have h := FitMenu.sparsePass_ticket u 0 3 p
  unfold rootSparse
  rw [h]
  rfl

def rootRow (u : ℕ) (hits : ℕ → ℕ) (bm : Menu) (i : Fin 3) (a : ℕ) : Bool :=
  rowOk (rootSparse u (rootMenu bm hits), u^3 * advanceUnit u 0 3 (H 3))
    (billWeight 2 i.val) (stagePair 0) a

theorem threeCharge_zero_row (base : Fin 3 → ℕ → Menu) (D : ThreeChainData base) (i : Fin 3)
    (a : ℕ) (ok : rootRow (Event.width i) (D.hits i) ((three base).base i 6) i a = true) :
    rowOk (threeCharge base D 0 i) (billWeight 2 i.val) (stagePair 0) a = true := by
  simp only [threeCharge, if_pos rfl, ↓reduceIte]
  rw [ticketRoot_eq_sparse]
  exact ok

#print axioms ticketRoot_eq_sparse
#print axioms threeCharge_zero_row
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
