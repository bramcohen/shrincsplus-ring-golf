import HT3LaunchLazyTable2752
import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

At count zero the end word of a lazy output equals its start word, so the start word is the address
of a slot of the heap: it is aligned, above the heap base, and a record of 32 bytes fits below the
upper limit. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u : MachineState} {w : List Word} {j p : Nat}

theorem Output.first_slot_ok (o : Output u w j 0 p) : slotOK (word u (addr j) 0) := by
  have c := o.count
  have hi := o.high
  unfold slotOK
  exact ⟨o.low,by omega,o.aligned⟩

#print axioms Output.first_slot_ok
end Alias29.U2752.HT3.Launch.Group.Lazy
