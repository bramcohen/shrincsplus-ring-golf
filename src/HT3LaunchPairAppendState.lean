import HT3LaunchPairAppendFrame
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The pair append after the 128 comparison carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Pair128.appendState {m : Mode} {h : Hash} {entry s u t v f : MachineState}
    (p : Pair128 m s u t) (b : PairAppend m h t v f 1 16) (a : CallerState entry t) :
    CallerState entry f :=
  a.move (b.inserted.regs .x2 (by decide)) (p.appendFrame b)

#print axioms Pair128.appendState
end Alias29.U2752.HT3.Launch.Group
