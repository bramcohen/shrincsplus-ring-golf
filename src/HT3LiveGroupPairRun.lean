import HT3LaunchGroupPair2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

A group pair run takes 255 steps and three HASH blocks. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem PairRun.run {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word} {j : Nat}
    {l r d : Word} (b : PairRun m h s u v w j l r d) : Runs m h u v 255 696 3 := by
  obtain ⟨a,x,b',t,head,_,steps,_,tail,_,run,_⟩ := b.trace
  exact LeafAll.price_eq
    (LeafAll.join (LeafAll.join (LeafAll.join head (LeafAll.steps steps)) tail) run)
    (by omega) (by omega) rfl

#print axioms PairRun.run
end Alias29.U2752.HT3.Launch.Group
