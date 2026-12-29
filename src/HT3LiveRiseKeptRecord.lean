import HT3LaunchMatched2752

/-! Statement and proofs; built by the lead before landing.

After a kept seek step from the rise state, the joined record at 0x321030 still holds. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Rise.kept_record {m : Mode} {h : Hash} {s x z p y : MachineState}
    (r : Rise m h s x z p) (kept : TopSeek.Kept p y) :
    JoinedRecord y 0x321030 0x3c3030 0x3c5790 (parentAnswer h z) 16 :=
  r.record.move (fun q _ => congrFun kept.mem q)

#print axioms Rise.kept_record
end Alias29.U2752.HT3.Launch.Group
