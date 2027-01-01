import SignLogReaderFields2752
import SignPathTriples
import VerifierSibling2752

/-! Statement and proofs; built by the lead before landing.

A path slot whose two stored words encode the wire field, with a zero third word, is a written path record. -/
namespace Alias29.U2752.SignerLog.Reader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.PackValue
open Alias29.U2752.Wire (fields Sig2752)
open Alias29.U2752.Signer.Scan

set_option autoImplicit false

theorem path_written {k : Fin 4} (sig : Sig2752 k) {t : MachineState} {j : Nat} (hj : j < 36)
    (z : PathWire.ZeroPads t)
    (eq : PathWire.words t (PathWire.addr (PathWire.slot j)) =
      (Alias29.U2752.Signer.Scan.HT3.low (sig.path (PathWire.slot j)).val, Alias29.U2752.Signer.Scan.HT3.high (sig.path (PathWire.slot j)).val)) :
    Written t.mem sig (179 - j) := by
  have idx : 179 - j = 144 + (PathWire.slot j).val := by
    simp only [PathWire.slot]; omega
  have small := lt_of_lt_of_le (sig.path (PathWire.slot j)).isLt
    (PathWire.field_size k (PathWire.slot j))
  have tri := PathWire.triple z eq small
  unfold Written
  rw [idx, Verifier.Sibling.field_value]
  refine ⟨t.mem, ?_, rfl, rfl, rfl⟩
  exact tri

#print axioms path_written
end Alias29.U2752.SignerLog.Reader
