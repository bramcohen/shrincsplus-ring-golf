import HT3LazyRightEmit

/-! Statement and proofs; built by the lead before landing.

The right-tip draw at frame 260 as one counted run: the 25 steps of the search followed by the pair
append of the zero-count scan make 72 steps, with the price 219 and one block. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s f t v z : MachineState} {a : Draw} {w : List Word}

theorem right_emit_run (front : Steps m.image f 25 25 t) (back : Returned m h s f t v z a w 0 1 0) :
    Runs m h f z 72 219 1 :=
  LeafAll.price_eq (LeafAll.join (LeafAll.steps front) back.append.run)
    (by simp [scanSteps, TopTwins.scanCost] <;> omega)
    (by simp [scanSteps, TopTwins.scanCost] <;> omega) rfl

#print axioms right_emit_run
end Alias29.U2752.HT3.Launch.Group.Lazy
