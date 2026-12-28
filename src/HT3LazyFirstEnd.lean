import HT3LazyFirstFinish
import HT3LaunchLazyTable2752

/-! Statement and proofs; built by the lead before landing.

At count zero the final slot after the first lazy insertion is exactly one record of 32 bytes beyond
the original start word of the output. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {p i : Nat}

theorem Returned.first_end (b : Returned m h s u t v z a w 0 p i) (o : Output u w a.j 0 p) :
    (TopHash.slot z).toNat = (word u (addr a.j) 0).toNat + 32 := by
  have c := o.count
  rw [b.slot_after, b.finish]
  omega

#print axioms Returned.first_end
end Alias29.U2752.HT3.Launch.Group.Lazy
