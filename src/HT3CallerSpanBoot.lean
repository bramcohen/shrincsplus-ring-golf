import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The caller frame and the caller state of the HT3 launch keep the whole boot span, from 0x70678 to 0x710e0. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {entry s t : MachineState}

theorem CallerFrame.span_boot (f : CallerFrame s t) :
    ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = s.getMem x :=
  fun x lo hi => f x (Or.inr (Or.inl ⟨by omega, by omega⟩))

theorem CallerState.span_boot (a : CallerState entry t) :
    ∀ x : Word, 0x70678 ≤ x.toNat → x.toNat < 0x710e0 → t.getMem x = entry.getMem x :=
  fun x lo hi => a.packer x (by omega) hi

#print axioms CallerFrame.span_boot
#print axioms CallerState.span_boot
end Alias29.U2752.HT3.Launch
