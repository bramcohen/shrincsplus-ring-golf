import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

A third return from u to w with count j is a run of exactly j plus 21 steps. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.steps {m : Mode} {u w : MachineState} {j : Nat}
    (b : ThirdReturn m u w j) : Steps m.image u (j+21) (j+21) w := by
  obtain ⟨x,scan,_,up,_⟩ := b.trace
  exact scan.trans up

#print axioms ThirdReturn.steps
end Alias29.U2752.HT3.Launch
