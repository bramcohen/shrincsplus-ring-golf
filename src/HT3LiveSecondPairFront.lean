import HT3LaunchSecondPair2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The run from the fourth seek state to the second pair takes 97 steps and one HASH block. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondPair.front {m : Mode} {h : Hash} {s v w : MachineState}
    (b : SecondPair m h s v w) : Runs m h v w 97 244 1 := by
  obtain ⟨u,x,y,path,_,s1,_,s2,_,s3,_⟩ := b.trace
  exact LeafAll.price_eq
    (LeafAll.join (LeafAll.join (LeafAll.join path (LeafAll.steps s1)) (LeafAll.steps s2))
      (LeafAll.steps s3)) (by omega) (by omega) rfl

#print axioms SecondPair.front
end Alias29.U2752.HT3.Launch
