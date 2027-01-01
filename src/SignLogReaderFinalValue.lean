import SignLogReaderTrace2752

/-! Statement and proofs; built by the lead before landing.

The newest observation of a field in a trace is that field's wire value. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Wire (fields Sig2752)
set_option autoImplicit false

theorem final_value {k : Fin 4} {sig : Sig2752 k} {m : Memory} {xs : List (Nat × Nat)}
    {i v : Nat} (tr : Trace xs m) (fin : Final xs i v) (hi : i < 180)
    (eq : inputs m = fields sig) : v = (fields sig).getD i 0 := by
  obtain ⟨before, after, hx, fresh⟩ := fin
  rw [hx] at tr
  have w := (tr.latest hi fresh).value
  rw [← eq, inputs_get m hi]
  exact w.symm

#print axioms final_value
end Alias29.U2752.SignerLog.Reader
