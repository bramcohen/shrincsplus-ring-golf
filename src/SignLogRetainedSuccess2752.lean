import SignRouteOfferFrame

/-! See SignLogRetainedCalls2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent)
open Stores.UpperOffer (query regs Pair)
open Stores.UpperOffer.Callback (Completed Back)

def SelectedUpper (h : Hash) (l : Layer) (t : MachineState) : Prop :=
  ∃ v, Pair (regs v) ∧ Completed (parent l) v t (h (query (parent l) v)) ∧ Back (parent l) t 1

#print axioms SelectedUpper

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
