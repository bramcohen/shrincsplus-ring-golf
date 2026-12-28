import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

At the fourth search state, the register that holds the root frame address is 0x92040. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s y : MachineState} {k : Nat}

theorem FourthSeek.root_reg (f : FourthSeek m h s y k) : y.getReg .x6 = 0x92040 := by
  obtain ⟨v,_,_,_,_,_,_,a,_⟩ := f.suffix
  exact ((f.regs .x6 (by decide)).trans (a.regs .x6 (by decide)).symm).trans a.ref

#print axioms FourthSeek.root_reg
end Alias29.U2752.HT3.Launch
