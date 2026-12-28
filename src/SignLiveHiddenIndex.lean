import HonestSaltHistory
import RefreshWire2752

/-! Statement and proofs; built by the lead before landing.

Hiding the message family of a hash does not change the stream index. -/
namespace Alias29.Contest.SaltWire
open ShrincsGolf RiscvZkvm.Rv64 Alias29.SignRetry
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem index_hidden (s : MachineState) (h : Hash) (j : Nat) :
    index s (hide s h) j = index s h j := by
  unfold index
  rw [(hidden s h).outside _ (Uniform2752.Refresh.seed_out s)]

#print axioms index_hidden
end
end Alias29.Contest.SaltWire
