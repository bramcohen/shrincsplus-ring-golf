import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After a kept seek step from the rise state, the retained bank still agrees with the answer state. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Rise.kept_marks {m : Mode} {h : Hash} {s x z p y : MachineState}
    (r : Rise m h s x z p) (kept : TopSeek.Kept p y) :
    ∀ q, Retained.Bank q → y.getMem q = z.getMem q :=
  fun q bank => (congrFun kept.mem q).trans (r.marks q bank)

#print axioms Rise.kept_marks
end Alias29.U2752.HT3.Launch.Group
