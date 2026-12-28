import HT3LaunchFifth2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The run through the fifth seek takes 147 steps and one HASH block. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem FifthSeek.run {m : Mode} {h : Hash} {s t u z : MachineState}
    (f : FifthSeek m h s t u z) : Runs m h u z 147 294 1 := by
  obtain ⟨w,x,y,a,b,insert,_,up,_,_,first,_,second,_,last,_,_⟩ := f.trace
  exact LeafAll.price_eq
    (LeafAll.join insert (LeafAll.steps (((up.trans first).trans second).trans last)))
    (by omega) (by omega) rfl

#print axioms FifthSeek.run
end Alias29.U2752.HT3.Launch
