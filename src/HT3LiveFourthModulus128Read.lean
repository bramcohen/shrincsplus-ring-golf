import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

The fourth seek state keeps the modulus word of frame 128. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.modulus128_read {m : Mode} {h : Hash} {s v : MachineState} {k : Nat} (f : FourthSeek m h s v k) :
    v.getMem (Frames.addr 128 + 8) = s.getMem (Frames.addr 128 + 8) :=
  f.keep (Frames.addr 128 + 8) (by unfold thirdSafe; decide) (by decide) (by decide)

#print axioms FourthSeek.modulus128_read
end Alias29.U2752.HT3.Launch
