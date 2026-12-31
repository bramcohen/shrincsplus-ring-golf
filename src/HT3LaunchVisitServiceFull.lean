import HT3LaunchVisitFullState
import HT3LaunchLazyPersistent2752

/-! Statement and proofs; built by the lead before landing.

A one-pair lazy visit finishes, exits at the bottom and keeps the caller state. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Visit.service_full {m : Mode} {h : Hash} {entry s u t z : MachineState}
    {c : Nat → Nat} {a : Draw} {x y : Nat} (v : Visit m h s u t z c a x y 1)
    (ask : Asking m u c a) (state : CallerState entry u) :
    Finished m h s u z c (post c a 1) a (x+y) 1 1 ∧ BottomExit m s z (post c a 1) a.j 1 ∧
      CallerState entry z :=
  ⟨v.finish ask, v.exit ask, v.full_callerState ask state⟩

#print axioms Visit.service_full
end Alias29.U2752.HT3.Launch.Group.Lazy
