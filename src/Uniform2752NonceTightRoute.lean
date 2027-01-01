import Uniform2752NonceMarkTest
import Uniform2752ReaderBalance

/-! NonceTightFees2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace MarkCapacity


open Short2755.Windows (floorQ)

theorem table_bounds : ∀ j : Fin 14,
    ((actionTable2752 j).k ≤ 1 ∨ (actionTable2752 j).fee = 0) ∧
    (actionTable2752 j).fee ≤ floorQ ∧
    (j ∈ ({11,7,9,4,12,13} : Finset (Fin 14)) → j ≠ 7 →
      (actionTable2752 j).fee < floorQ) := by
  decide +kernel

theorem charged_fee (e : ℕ) (j : Fin 14) (t : Answer → Prop) :
    (guarded (charged e ⟨j,true,t⟩)).rate.fee = (actionTable2752 j).fee := by
  have eq : (⟨j,true,t⟩ : Bid).rate.k = (actionTable2752 j).k := rfl
  rw [charged,eq]
  split
  · rfl
  · rename_i h
    have zero := (table_bounds j).1.resolve_left (by omega)
    exact (show (guarded (silentBid 0)).rate.fee = 0 from rfl).trans zero.symm

variable (p : Desk sz) (r : IndexAt sz → Fin 14) (T : IndexAt sz → Answer → Prop)

def routedFee : Fin 14 ⊕ IndexAt sz → ℚ
  | .inl j => (actionTable2752 j).fee
  | .inr k => (actionTable2752 (r k)).fee

theorem fee_at {q : ℕ} (v : Fin q → Snap sz) (d : Tape q) (i : Fin q) :
    (tickAt p r T v d i).rate.fee = routedFee r (route (v i)) := by
  change (act padding (fun _ => proposal p r T) (funds p r T v d i.val) (v i)).rate.fee = _
  rw [act_eq]
  cases route (v i) with
  | inl j => exact charged_fee (funds p r T v d i.val) j (fun _ => False)
  | inr k => exact charged_fee (funds p r T v d i.val) (r k) (T k)

theorem routed_le (z : Fin 14 ⊕ IndexAt sz) :
    routedFee r z ≤ routedFee (fun _ => 7) z := by
  cases z with
  | inl j => exact le_rfl
  | inr k => exact (table_bounds (r k)).2.1

#print axioms table_bounds
#print axioms charged_fee
#print axioms fee_at
#print axioms routed_le
end MarkCapacity
end
end Uniform2754.Compiler.Tape.ReaderService
