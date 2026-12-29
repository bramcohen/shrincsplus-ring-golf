import HT3LiveThirdStoredStart
import HT3LiveExitStart

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the start word of frame 514 is 0x4bbe20. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_start {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 514) 0 = 0x4bbe20 :=
  (out.start_word e.frame).trans e.stored_start

#print axioms ThirdEntry.exit_start
end Alias29.U2752.HT3.Launch
