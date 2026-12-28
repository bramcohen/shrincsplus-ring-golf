import HT3LaunchGroupTip2752
import LeafAllChain

/-! Statement and proofs; built by the lead before landing.

The tip step of a group run takes 72 steps and one HASH block. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Tip.run {m : Mode} {h : Hash} {s u v : MachineState} {w : List Word} {j : Nat}
    {d : Word} (b : Tip m h s u v w j d) : Runs m h u v 72 219 1 := by
  obtain ⟨t,path,_,steps,_⟩ := b.trace
  exact LeafAll.price_eq (LeafAll.join path (LeafAll.steps steps)) (by omega) (by omega) rfl

#print axioms Tip.run
end Alias29.U2752.HT3.Launch.Group
