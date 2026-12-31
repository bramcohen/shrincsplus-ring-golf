import HT3LaunchLazyAgain2752
import HT3LaunchVisitFullState

/-! Statement and proofs; built by the lead before landing.

The first loaded pair is served and parked, and the caller state of the launch is carried to the parked state. -/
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

theorem first_service_state {entry : MachineState} (r : Loaded m h seed ra sp s)
    (state : CallerState entry s) :
    ∃ t, Service m h s s t initialCount firstCounts 256 162 1 1 ∧
      Parked m s t firstCounts (firstDraw.next 0) ∧ CallerState entry t := by
  obtain ⟨_,t,visit,b,_⟩ := first_join r
  have ask := first_ask r
  obtain ⟨i,lt,park⟩ := visit.park ask
  have hi : i < 1 := lt
  have zero : i = 0 := by omega
  subst i
  have pre (j : Nat) (_ : Away firstDraw.j j) : Work m h s s s initialCount initialCount j 0 0 :=
    Work.ordinary (initial r) (.refl _) ⟨fun _ _ => rfl,rfl⟩
  exact ⟨t,b.extend (by decide) ask.hi (visit.exit ask) pre (by decide) (.inl rfl),park,
    visit.full_callerState ask state⟩

#print axioms first_service_state
end Alias29.U2752.HT3.Launch.Group.Lazy
