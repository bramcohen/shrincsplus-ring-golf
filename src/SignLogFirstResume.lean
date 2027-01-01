import HT3FirstReturn2752
import SignLogTopSeekCode
import SignLogTopTwinsCode

/-! Statement and proofs; built by the lead before landing.

In the failure-log signer image the twins code at 0x5c74 hands the first entry back to seek at 0x5a3c within 29 steps. -/
namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem first_resume {s u : MachineState} {a : BitVec 256} (pc : u.pc = 0x5c74)
    (stored : HT3.FirstEntry.Stored s u a) :
    ∃ w i, Steps image u i i w ∧ i ≤ 29 ∧ w.pc = 0x5a3c ∧ HT3.FirstEntry.Parent u w :=
  HT3.FirstEntry.resume top_twins_code top_seek_code (by decide) pc stored

#print axioms first_resume
end Alias29.U2752.SignerLog
