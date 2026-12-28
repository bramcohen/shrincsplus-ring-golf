import HT3LaunchLazySearch2752

/-! Statement and proofs; built by the lead before landing.

At a found partner, the right child drawn for the pair is a valid slot destination. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {u t : MachineState} {a : Draw} {i : Nat}

theorem Found.right_slot_ok (b : Found m u t a i) (l : Layout u a) : slotOK (a.rhs i) := by
  rw [Draw.rhs]
  split
  · exact l.valid
  · exact l.partner b.lt

#print axioms Found.right_slot_ok
end Alias29.U2752.HT3.Launch.Group.Lazy
