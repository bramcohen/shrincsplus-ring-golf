import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

The second pair state keeps the modulus word of frame 128. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.modulus128_read {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t) :
    t.getMem (Frames.addr 128 + 8) = v.getMem (Frames.addr 128 + 8) :=
  b.keep (Frames.addr 128 + 8) (by unfold fourthSafe; decide)

#print axioms SecondPair.modulus128_read
end Alias29.U2752.HT3.Launch
