import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

Four consecutive 18 step transitions make 72 steps. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem steps_four_eighteen {m : Mode} {p a b c y : MachineState}
    (one : Steps m.image p 18 18 a) (two : Steps m.image a 18 18 b)
    (three : Steps m.image b 18 18 c) (four : Steps m.image c 18 18 y) :
    Steps m.image p 72 72 y :=
  ((one.trans two).trans three).trans four

#print axioms steps_four_eighteen
end Alias29.U2752.HT3.Launch.Group
