import HT3LazyRightRun
import HT3LaunchLazyExecute2752

/-! Statement and proofs; built by the lead before landing.

The right tip draw at frame 260 is one lazy transition of 72 steps with one block: the 25 steps of the
search and the matching returned witness at count zero are the right disjunct with index zero, and the
counted run is `right_emit_run`. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s f t v z : MachineState} {a : Draw} {w : List Word}

theorem right_transition (front : Steps m.image f 25 25 t)
    (back : Returned m h s f t v z a w 0 1 0) :
    Transition m h s f z a w 16 0 1 72 1 :=
  ⟨right_emit_run front back, back.marks,
    .inr ⟨rfl, 0, t, v, by simp [scanSteps, TopTwins.scanCost], front, back⟩⟩

#print axioms right_transition
end Alias29.U2752.HT3.Launch.Group.Lazy
