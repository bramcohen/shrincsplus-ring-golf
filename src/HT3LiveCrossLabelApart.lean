import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

The label word of a record at a valid slot destination is not the step word of any frame below 412. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem live_cross_label_apart {j : Nat} {l : Word} (hj : j < 412) (slot : slotOK l) :
    l + 24 ≠ Frames.addr j + 24 := by
  have cur := Frames.addr_nat (j := j) (by omega)
  have low := slot.1
  intro eq
  have same := (BitVec.add_left_inj _).mp eq
  have t := congrArg BitVec.toNat same
  omega

#print axioms live_cross_label_apart
end Alias29.U2752.HT3.Launch.Group
