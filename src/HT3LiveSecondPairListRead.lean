import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

The second pair state keeps the list word of frame 257. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.list257_read {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t) :
    t.getMem (Frames.addr 257) = v.getMem (Frames.addr 257) :=
  b.keep (Frames.addr 257) (by unfold fourthSafe; decide)

#print axioms SecondPair.list257_read
end Alias29.U2752.HT3.Launch
