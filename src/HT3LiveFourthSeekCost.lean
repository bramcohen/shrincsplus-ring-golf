import HT3LaunchFourth2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The run to the fourth seek state costs 312 plus the count steps and three HASH blocks. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FourthSeek.cost {m : Mode} {h : Hash} {s y : MachineState} {k : Nat}
    (f : FourthSeek m h s y k) : Runs m h s y (312+k) (753+k) 3 := by
  obtain ⟨v,u,w,i,j,hi,hj,hk,front,_,second,_,third,_,last,_⟩ := f.trace
  exact LeafAll.price_eq
    (LeafAll.join (LeafAll.join (LeafAll.join front second) (LeafAll.steps third))
      (LeafAll.steps last)) (by omega) (by omega) rfl

#print axioms FourthSeek.cost
end Alias29.U2752.HT3.Launch
