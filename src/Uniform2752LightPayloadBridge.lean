import Uniform2754LightBillPayload
import Uniform2752LightFiniteBudget
import Uniform2754LightPooledFixedBridge

/-! UNTESTED (never built; no toolchain). Port of the 2,753 module `Uniform2754LightPayloadBridge` (copied unchanged: it contains no allowance numeral and calls no allowance-bearing theorem; only the imports point at the 2,752 ports). Original note: UNTESTED. Three width factors and one bounded vector equality per load suffice to transfer a flat bill. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (Agree Payload packBill readBill readBill_agree bankWeight)

def payloadSlice (q : ℕ) (v : Payload) :=
  fun (i : Fin 3) (n : Fin (if q = 3 then 42 else 43)) => v i n.val

theorem payload_agree {w : Fin 3 → ℕ × ℕ} (hw : ∀ i, w i = widthWeight i)
    (t : Fin 28) (F : FittedLoad) (hits : Fin 3 → ℕ → ℕ)
    (amount : ℕ → Fin 3 → ℕ) (v : Payload)
    (hv : payloadSlice (t.val+1) v =
      payloadSlice (t.val+1) (packBill (pooledInputs t F hits amount))) :
    Agree (t.val+1) (readBill w (t.val+1) v) (pooledInputs t F hits amount) := by
  apply readBill_agree
  · intro i
    rw [bankWeight, hw i, pooledWeight, Load.pooled_fixed_fin i (t.val+1) (by omega)]
  · intro i n hn
    exact congrFun (congrFun hv i) ⟨n, hn⟩

#print axioms payload_agree
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
