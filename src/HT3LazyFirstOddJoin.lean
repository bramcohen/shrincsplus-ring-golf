import HT3LazyFirstChild
import HT3LazyFirstLabel
import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

After the first lazy insertion at an odd frame 2j+1, the completed child joins its waiting parent: the
child is the first child of the returned state, the label at its start word is zero, and the parent
insertion follows from `Built.join`, with the parent writes of the odd frame listed first. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp d l : Word} {w : List Word} {i j p : Nat}

theorem first_odd_join (b : Returned m h s u t v z a w 0 1 i) (layout : Layout u a)
    (o : Output u w a.j 0 1) (ha : a.j = 2*j+1) (root : Loaded m h seed ra sp s)
    (pending : Group.Waiting z j l 0)
    (table : Group.emptyAt (Group.parentWrites (2*j+1) ++ w) j d p) :
    ∃ t' x, Runs m h z x 72 219 1 ∧
      LazyJoin m h z t' x (addr j) (addr (j/2)) d l (word u (addr (2*j+1)) 0) p ∧
      Built m s z x (Group.parentWrites (2*j+1) ++ w) (Group.parentWrites j) j d := by
  have child := b.first_child layout o
  have zero := b.first_label o
  rw [ha] at child zero
  exact child.join root pending zero table

#print axioms first_odd_join
end Alias29.U2752.HT3.Launch.Group.Lazy
