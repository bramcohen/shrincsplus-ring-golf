import HT3LiveCrossLabel
import HT3LiveCrossStart

/-! Statement and proofs; built by the lead before landing.

The three reads of a waiting frame survive the zero draw of a parent frame below 412. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u v : MachineState} {l key : Word} {j : Nat}

theorem live_cross_waiting (hj : j < 412) (slot : slotOK l) (z : AfterZero (addr j) u v)
    (start : TopSeek.word u (addr (2*j)) 0 = l) (label : TopSeek.label u l = key) :
    Waiting v j l key :=
  ⟨z.step, live_cross_start hj z start, live_cross_label hj slot z label, slot⟩

#print axioms live_cross_waiting
end Alias29.U2752.HT3.Launch.Group
