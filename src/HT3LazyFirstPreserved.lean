import HT3LazyFirstPreserves
import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

After the pair call, the words below the original start word of the output are preserved outside the
two parent writes, and the retained mark bank is unchanged: this is the preservation record of the
completed child. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.preserved (b : Returned m h s u t v z a w n p i) :
    Preserves u z (parentWrites a.j) (word u (addr a.j) 0) :=
  ⟨fun q lo hi ne => b.keep_below_start q lo hi ne,b.marks⟩

#print axioms Returned.preserved
end Alias29.U2752.HT3.Launch.Group.Lazy
