import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

The address of the left child of a frame below 412 is not the step word of the frame. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem live_cross_start_apart {j : Nat} (hj : j < 412) :
    Frames.addr (2*j) ≠ Frames.addr j + 24 := by
  have cur := Frames.addr_nat (j := j) (by omega)
  have child := Frames.addr_nat (j := 2*j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  intro eq
  have t := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),n] at t
  omega

#print axioms live_cross_start_apart
end Alias29.U2752.HT3.Launch.Group
