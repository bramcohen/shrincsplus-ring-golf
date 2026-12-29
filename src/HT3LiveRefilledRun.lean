import HT3LaunchRefilled2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

A refilled draw runs in 182 plus the scan steps, with one HASH block. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refilled.run {m : Mode} {h : Hash} {s z y : MachineState} {k : Nat}
    (a : Refilled m h s z y k) : Runs m h z y (182+k) (329+k) 1 := by
  obtain ⟨u,v,steps,_,_,path,tail,_,_⟩ := a.trace
  exact LeafAll.price_eq (LeafAll.join (LeafAll.join (LeafAll.steps steps) path)
    (LeafAll.steps tail)) (by omega) (by omega) (by omega)

#print axioms Refilled.run
end Alias29.U2752.HT3.Launch.Group
