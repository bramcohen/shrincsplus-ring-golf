import SignLogCapMomentTopTrace2752
import SignLogA5JointReturn2752

/-! See docs/reduction/AltStoppedReturned2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open SignerLog.HT3Clear (dualTrace)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

/-- The same top trace supplies the successful installed return. -/
theorem top_trace_returned (sk : SecretKey) (m : Message) (h : Hash) (p : Node × Node)
    (picked : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ t, Returned sk m h p t := by
  obtain ⟨t, n, pc, _, _, path, _, success, packed⟩ := Price.top_call_trace_data sk m h
  have pickedTop : evalWithAnswerFn h (Price.topTree sk) = some p := picked
  obtain ⟨hit, pair, span, _⟩ := success p pickedTop
  rw [pickedTop] at packed
  have topPrefix := (Price.returnPrefix path.live path.observed path.trace).1
  obtain ⟨_, v, k, _, back, cap, priced, _⟩ := pricedReturn sk m h
  have pricedPrefix := (dualTrace priced).2.1
  have topResult := topPrefix.finish (.inl pc) (show n ≤ n + k by omega)
  have pricedResult := pricedPrefix.finish (.inl back.2.1) (show k ≤ n + k by omega)
  have lengthEq : n = k := congrArg Prod.snd (topResult.symm.trans pricedResult)
  have bounded : n ≤ 4416094483 := by omega
  exact ⟨t, Returned.of_top_back packed.toTopBack hit pair span bounded path.observed path.trace⟩

#print axioms top_trace_returned
end Alias29.U2752.LogCap.BootProof
