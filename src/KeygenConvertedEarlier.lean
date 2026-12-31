import LeafAllStart
import HT3CoeffFrame

/-! Statement and proofs; built by the lead before landing.

The keygen coefficient conversion at a group head leaves every word below the first leaf triple of the group unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
open Signer.HT3Coeff (Earlier)
set_option autoImplicit false

theorem Converted.earlier {u t : MachineState} {g : Nat}
    (c : Converted .keygen u t g) : Earlier u t (12*g) := by
  intro p lo _
  apply c.frame
  unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
  exact ⟨.inr (by omega), .inr (by omega)⟩

#print axioms Converted.earlier
end Alias29.U2752.LeafAll
