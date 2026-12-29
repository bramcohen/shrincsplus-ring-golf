import TopCall2752

/-! Statement and proofs; built by the lead before landing.

The control area call leaves every address below 0x2000, from 0x6210 up to 0x80000, or from 0xff6000 up unchanged. -/
namespace Alias29.U2752.TopCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Leaves.caller_frame {base : Word} {s t : MachineState} (call : Leaves base s t) {q : Word}
    (hq : q.toNat < 0x2000 ∨ (0x6210 ≤ q.toNat ∧ q.toNat < 0x80000) ∨ 0xff6000 ≤ q.toNat) :
    t.getMem q = s.getMem q :=
  call.frame q (by rintro rfl; exact absurd hq (by decide))
    (by rintro rfl; exact absurd hq (by decide))

#print axioms Leaves.caller_frame
end Alias29.U2752.TopCall
