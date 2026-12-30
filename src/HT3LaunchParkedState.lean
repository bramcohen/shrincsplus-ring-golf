import HT3LaunchLazyAgain2752
import HT3LaunchRoundState

/-! Statement and proofs; built by the lead before landing.

An empty parked row resumes into a scan round and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Parked.empty_state {m : Mode} {h : Hash} {entry s u t : MachineState}
    {seed : BitVec 128} {ra sp : Word} {c d : Nat → Nat} {a : Draw} {x y : Nat}
    (p : Parked m s u c a) (endRow : a.remaining = 0) (room : c a.j < Frames.capacity a.j)
    (w : Aside m h s u t c d a.j x y) (pc : t.pc = seek m)
    (frame : t.getReg .x4 = addr a.j) (mode : t.getReg .x7 = 0)
    (r : Loaded m h seed ra sp s) (state : CallerState entry t) :
    ∃ z, Round m h s t z d a 25 30 0 ∧ Asking m z d a.otherSide ∧ Inventory s z d ∧
      CallerState entry z := by
  obtain ⟨z, scan, ask, inv⟩ := p.empty endRow room w pc frame mode r
  obtain ⟨arrival, _⟩ := p.resume w pc frame mode
  have free : d a.j < Frames.capacity a.j := by rw [w.length]; exact room
  exact ⟨z, scan, ask, inv, Round.callerState scan arrival.toDemand w.inventory free state⟩

#print axioms Parked.empty_state
end Alias29.U2752.HT3.Launch.Group.Lazy
