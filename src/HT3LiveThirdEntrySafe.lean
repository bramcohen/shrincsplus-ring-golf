import HT3LaunchThirdStore2752

/-! Statement and proofs; built by the lead before landing.

The third entry keeps every word that is safe for the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.safe_read {m : Mode} {h : Hash} {s v u : MachineState} (e : ThirdEntry m h s v u)
    {p : Word} (safe : thirdSafe p) : u.getMem p = v.getMem p := by
  have lo := safe.1
  have hi := safe.2.1
  exact e.keep p (.inr (by omega)) (.inl (by omega))

#print axioms ThirdEntry.safe_read
end Alias29.U2752.HT3.Launch
