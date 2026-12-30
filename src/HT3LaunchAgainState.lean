import HT3LaunchLazyAgain2752
import HT3LaunchParkedState

/-! Statement and proofs; built by the lead before landing.

The first loaded pair resumes after its saved cursor and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem first_again_state {entry : MachineState} (r : Loaded m h seed ra sp s) :
    ∃ t, Service m h s s t initialCount firstCounts 256 162 1 1 ∧
    ∀ {u d x y}, Aside m h s t u firstCounts d 256 x y →
      u.pc = seek m → u.getReg .x4 = addr 256 → u.getReg .x7 = 0 → CallerState entry u →
      ∃ z, Round m h s u z d (firstDraw.next 0) 25 30 0 ∧
        Asking m z d (request 256 1 false 0) ∧ Inventory s z d ∧
        Runs m h s z (192+x) (486+x+147*y) (2+y) ∧
        (∀ q, Retained.Bank q → z.getMem q = s.getMem q) ∧ CallerState entry z := by
  obtain ⟨t,service,park⟩ := first_service r
  refine ⟨t,service,?_⟩
  intro u d x y work pc frame mode state
  obtain ⟨z,scan,ask,inv,state'⟩ := park.empty_state (by decide) (by decide) work pc frame mode r state
  obtain ⟨run,_,marks,_⟩ := service.bound
  exact ⟨z,scan,ask,inv,LeafAll.price_eq (LeafAll.join (LeafAll.join run work.run) scan.run)
    (by omega) (by omega) (by omega),
    fun q hq => (scan.marks q hq).trans ((work.marks q hq).trans (marks q hq)), state'⟩

#print axioms first_again_state
end Alias29.U2752.HT3.Launch.Group.Lazy
