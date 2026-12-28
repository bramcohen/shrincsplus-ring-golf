import HT3LazyFirstChild
import HT3LazyFirstLabel
import HT3LaunchGroupSide2752

/-! Statement and proofs; built by the lead before landing.

After the first lazy insertion at an even frame 2j, the completed child crosses to its sibling in 39
steps: the child is the first child of the returned state, the label at its start word is zero, and
the crossing follows from `Built.cross`. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {seed : BitVec 128} {ra sp : Word} {w : List Word} {i j : Nat}

theorem first_even_return (b : Returned m h s u t v z a w 0 1 i) (layout : Layout u a)
    (o : Output u w a.j 0 1) (ha : a.j = 2*j) (root : Loaded m h seed ra sp s)
    (ok : canCross (parentWrites (2*j) ++ w) j) :
    ∃ y, Steps m.image z 39 39 y ∧
      Crossed m s z y (parentWrites (2*j) ++ w) j (word u (addr (2*j)) 0) := by
  have child := b.first_child layout o
  have zero := b.first_label o
  rw [ha] at child zero
  exact child.cross root zero ok

#print axioms first_even_return
end Alias29.U2752.HT3.Launch.Group.Lazy
