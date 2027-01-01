import HT3LiveCrossLabelApart
import TopSeekZero
import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

A record label at a valid slot destination survives the zero draw of a parent frame below 412. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u v : MachineState} {l key : Word} {j : Nat}

theorem live_cross_label (hj : j < 412) (slot : slotOK l) (z : AfterZero (addr j) u v)
    (label : TopSeek.label u l = key) : TopSeek.label v l = key := by
  have same := z.keep (l + 24) (live_cross_label_apart hj slot)
  change (extractWord32 (v.getMem (l + 24)) 0).zeroExtend 64 = _
  rw [same]
  exact label

#print axioms live_cross_label
end Alias29.U2752.HT3.Launch.Group
