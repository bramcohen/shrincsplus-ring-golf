import HT3LazyFirstEnd
import HT3LazyFirstSlot
import HT3LazyFirstPreserved
import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

After the first lazy insertion into an output, the returned state is a completed child: the program
counter, mode, frame, parent, start and final slot are those of a node whose record starts at the
original start word, and the heap, link and preserved words are those of the lazy return with the two
parent writes listed first. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {p i : Nat}

theorem Returned.first_child (b : Returned m h s u t v z a w 0 p i) (l : Layout u a)
    (o : Output u w a.j 0 p) :
    Built m s u z w (parentWrites a.j) a.j (word u (addr a.j) 0) := by
  have lo := l.lo
  have hi := l.hi
  exact ⟨b.append.pc,b.append.mode,b.frame,b.parent,b.start,b.first_end o,⟨lo,by omega⟩,
    o.first_slot_ok,b.live,b.link,b.preserved⟩

#print axioms Returned.first_child
end Alias29.U2752.HT3.Launch.Group.Lazy
