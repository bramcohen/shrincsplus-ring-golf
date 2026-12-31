import HT3WalkPickedSaved
import SignLogTopCallCode

/-! Statement and proofs; built by the lead before landing.

A picked first-pass offer with the saved signer link finishes the top call and returns its narrowed pair. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
set_option autoImplicit false

theorem picked_finish {T : Leaves} {s t : MachineState} {a c : Tree}
    (sv : TopCall.Saved s 0x1010) (h : RootOut 0x5808 T s t (.picked a c)) :
    ∃ u k, Steps Alias29.U2752.SignerLog.image t k k u ∧ k ≤ 10 ∧
      TopCall.Returned t u 0x1010 1 (a.val.setWidth 128, c.val.setWidth 128) := by
  have saved := picked_saved sv h
  obtain ⟨-, -, -, term⟩ := h
  obtain ⟨u, k, run, hk, out⟩ := Alias29.U2752.SignerLog.top_call_code.finish term saved
  exact ⟨u, k, run, hk, by simpa using out⟩

#print axioms picked_finish
end Alias29.U2752.Top.Mem
