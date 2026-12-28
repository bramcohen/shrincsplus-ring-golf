import HT3LaunchLazyJoin2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

A lazy join takes 72 steps and one HASH block. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LazyJoin.run72 {m : Mode} {h : Hash} {s t u : MachineState} {node up dest l r : Word} {p : Nat}
    (b : LazyJoin m h s t u node up dest l r p) : Runs m h s u 72 219 1 :=
  LeafAll.price_eq (LeafAll.join (LeafAll.steps b.matchRun) b.run) (by omega) (by omega) rfl

#print axioms LazyJoin.run72
end Alias29.U2752.HT3.Launch
