import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

The fourth seek state is reached after at most thirty extra steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.count_le {m : Mode} {h : Hash} {s y : MachineState} {k : Nat}
    (f : FourthSeek m h s y k) : k ≤ 30 := by
  obtain ⟨v,u,w,i,j,hi,hj,hk,_,_,_,_,_,_,_,_⟩ := f.trace
  omega

#print axioms FourthSeek.count_le
end Alias29.U2752.HT3.Launch
