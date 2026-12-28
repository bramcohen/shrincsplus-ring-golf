import HT3LazyOutputNode
import HT3LazyOutputCaller
import HT3LazyOutputNext
import HT3LazyOutputSpace
import HT3LaunchLazyExecute2752

/-! Statement and proofs; built by the lead before landing.

After a matched insertion returns, the output invariant holds again for the returned state: the node
and caller links are untouched by the two writes of the pair call, the fit and the modulus are those
of the previous output, the start word is the old one, the count equation holds at one more
insertion, and the spare room of two records before the call leaves room for one after it. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.output_next (b : Returned m h s u t v z a w n p i) (l : Layout u a)
    (o : Output u w a.j n p) (spare : (word u (addr a.j) 4).toNat + 64 ≤ 0x830000) :
    Output z (addr a.j :: (addr a.j + 24) :: w) (a.next i).j (n+1) p := by
  have hj : (a.next i).j = a.j := rfl
  rw [hj]
  have low := o.low
  have al := o.aligned
  refine ⟨o.node_after,Output.caller_after l o,o.fit,o.modulus,?_,?_,b.output_count o,
    b.space spare⟩
  · rw [b.start]; exact low
  · rw [b.start]; exact al

#print axioms Returned.output_next
end Alias29.U2752.HT3.Launch.Group.Lazy
