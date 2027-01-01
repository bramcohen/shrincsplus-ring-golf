import HT3RootSigner2752
import SignLogHT3WalkRecords2752

/-! Statement and proofs; built by the lead before landing.

A successful root acceptance whose returned state has readable lists, records and both root memberships makes the selected records of the incoming heap readable. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Accepted.readable {s t : MachineState} {ra : Word} {m n i j : Nat}
    (out : Accepted s t ra m n i j)
    (lists : Alias29.U2752.SignerLog.HT3Walk.Lists t)
    (records : Alias29.U2752.SignerLog.HT3Walk.Records t)
    (left : Alias29.U2752.SignerLog.HT3Walk.InList t 2 (t.getReg .x17))
    (right : Alias29.U2752.SignerLog.HT3Walk.InList t 3 (t.getReg .x18)) :
    Readable s i j := by
  have bound := Alias29.U2752.SignerLog.HT3Walk.readable lists records left right
  rw [out.source] at bound
  exact bound

#print axioms Accepted.readable
end Alias29.U2752.HT3.Root
