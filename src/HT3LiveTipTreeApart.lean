import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

The tree word at address 0x2008 is not the address of any frame below 824. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

theorem tip_tree_ne {j : Nat} (hj : j < 824) : (0x2008 : Word) ≠ Frames.addr j := by
  have cur := Frames.addr_nat (j := j) (by omega)
  intro eq
  have t := congrArg BitVec.toNat eq
  change 0x2008 = _ at t
  omega

#print axioms tip_tree_ne
end Alias29.U2752.HT3.Launch.Group
