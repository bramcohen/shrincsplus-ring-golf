import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

The saved-link word is not the step word of any frame below 412. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem live_cross_link_apart {j : Nat} (hj : j < 412) :
    (0xb2000 : Word) ≠ Frames.addr j + 24 := by
  have cur := Frames.addr_nat (j := j) (by omega)
  have n : (24 : Word).toNat = 24 := rfl
  intro eq
  have t := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),n] at t
  change 0xb2000 = _ at t
  omega

#print axioms live_cross_link_apart
end Alias29.U2752.HT3.Launch.Group
