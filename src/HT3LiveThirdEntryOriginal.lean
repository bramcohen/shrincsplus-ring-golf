import HT3LiveThirdEntrySafe
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

A third entry keeps every word that is safe for the third seek, as in the state before the seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.original_read {m : Mode} {h : Hash} {s v u : MachineState}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) {p : Word} (safe : thirdSafe p) :
    u.getMem p = s.getMem p :=
  (e.safe_read safe).trans (a.keep p safe)

#print axioms ThirdEntry.original_read
end Alias29.U2752.HT3.Launch
