import HT3LaunchLazyResult2752

/-! Statement and proofs; built by the lead before landing.

After the pair call returns, the start word of the frame is the old start word and the end word has
advanced by one record of 32 bytes. With the output count of the previous entry, the new count
equation holds at the increased number of insertions. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.output_count (b : Returned m h s u t v z a w n p i) (o : Output u w a.j n p) :
    (word z (addr a.j) 0).toNat + 32*(n+1) = (word z (addr a.j) 4).toNat := by
  have c := o.count
  have fin := b.finish
  rw [b.start]
  omega

#print axioms Returned.output_count
end Alias29.U2752.HT3.Launch.Group.Lazy
