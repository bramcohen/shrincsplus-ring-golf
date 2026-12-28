import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

The second pair state keeps the header word of frame 257. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false
open Frames (addr)

theorem SecondPair.header_read {m : Mode} {h : Hash} {s v t : MachineState} (b : SecondPair m h s v t) :
    t.getMem (addr 257 + 32) = v.getMem (addr 257 + 32) :=
  b.keep (addr 257 + 32) (by unfold fourthSafe; decide)

#print axioms SecondPair.header_read
end Alias29.U2752.HT3.Launch
