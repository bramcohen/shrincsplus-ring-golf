import HT3LiveHeapPrependWrite
import HT3LaunchLazyTable2752
import HT3LaunchReturn2562752

/-! Statement and proofs; built by the lead before landing.

A matched pair append after a found partner keeps the live heap over the write list extended by the frame
and its step word. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw} {i n p : Nat} {w : List Word}

theorem Found.append_heap (b : Found m u t a i) (l : Layout u a) (live : LiveHeap s u w)
    (o : Output u w a.j n p) (out : PairAppend m h t v z n p) :
    LiveHeap s z (Frames.addr a.j :: (Frames.addr a.j + 24) :: w) := by
  have prior := (b.toSaved.live l live).prepend_write (Frames.addr a.j)
  exact PairAppend.live out prior (by rw [b.frame]; simp) (by rw [b.toSaved.slots.1]; exact o.low)

#print axioms Found.append_heap
end Alias29.U2752.HT3.Launch.Group.Lazy
