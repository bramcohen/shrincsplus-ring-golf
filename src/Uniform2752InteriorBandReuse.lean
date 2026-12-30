import Uniform2752InteriorBandLaneTables
import Uniform2752InteriorBandLagRows

/-! Exact packed transport for the directional site prices.
See InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
open Uniform2752InteriorBandTransportCheckG Uniform2752InteriorBandLane
set_option autoImplicit false

def reuse (v : List (List Nat)) (s b f : Nat) (z : Bool) : Nat :=
  let rows := incoming v s b f z
  early z rows + joint z (jointPrices z rows) +
    (List.range 6).foldl (fun sum k => sum + late k (Uniform2752InteriorBandTransport.sel
        (rows.getD (5+k) []))) 0

theorem reuse_eq (v : List (List Nat)) (s b f : Nat) (z : Bool) :
    reuse v s b f z = fast (if z then FG else FN) z (incoming v s b f z) := by
  simp only [reuse,fast,joint_eq,late_eq]
  cases z <;> rfl

#print axioms reuse_eq
end Uniform2752InteriorBandRates
