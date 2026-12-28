import KeygenHandoffHeader256
import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

After the right entry of an h-free keygen handoff, the header word of frame 256 is still 0x3200. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Handoff0.header256_after_right {sk : SecretKey} {s u : MachineState} {a : BitVec 256}
    (h : Handoff0 sk s) (e : HT3.Launch.RightEntry .keygen s u a) :
    u.getMem (HT3.Frames.addr 256 + 32) = 0x3200 :=
  (e.keep (HT3.Frames.addr 256 + 32) (.inr (by decide)) (.inl (by decide))).trans h.header256

#print axioms Handoff0.header256_after_right
end Alias29.U2752.KeygenPath
