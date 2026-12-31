import TreeLeafPrf2752
import HT3CoeffFrame

/-! Statement and proofs; built by the lead before landing.

The PRF segment of a keygen group refresh leaves every word below the first leaf triple of the group unchanged. -/
namespace Alias29.U2752.TreeLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.HT3Coeff (Earlier)
set_option autoImplicit false

theorem Preserved.earlier {s u : MachineState} {g : Nat} (b : Preserved s u g) :
    Earlier s u (12*g) := by
  intro p lo _
  have c : calls g ≤ 13 := by unfold calls size; omega
  exact b.frame p (.inr (by omega)) (.inr (by omega))

#print axioms Preserved.earlier
end Alias29.U2752.TreeLeaf
