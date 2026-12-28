import Uniform2752KeygenHandoff

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the label word of the left record in frame 512 is zero, as a natural number. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Handoff0.left_label512 {sk : SecretKey} {w : MachineState} (h : Handoff0 sk w) :
    (extractWord32 (w.getMem 0x4bbb68) 0).toNat = 0 := by
  obtain ⟨s,u,a,stored,parent⟩ := h.shape
  rw [parent.keep 0x4bbb68 (by decide) (by decide)]
  exact stored.label

#print axioms Handoff0.left_label512
end Alias29.U2752.KeygenPath
