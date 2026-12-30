import HT3LaunchRefill1282752
import HT3LaunchAppendPair2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

The pair append after the 128 comparison keeps every caller address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Pair128.appendFrame {m : Mode} {h : Hash} {s u t v f : MachineState}
    (p : Pair128 m s u t) (b : PairAppend m h t v f 1 16) : CallerFrame t f :=
  CallerFrame.inserted b.inserted p.compared.frame (by decide)
    (by rw [p.slot]; decide)

#print axioms Pair128.appendFrame
end Alias29.U2752.HT3.Launch.Group
