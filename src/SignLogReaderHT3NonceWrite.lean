import SignHeadExact
import SignHT3OpenValues
import SignLogReaderFields2752

/-! Statement and proofs; built by the lead before landing.

The fixed field 137 holds the nonce of the selected HT3 opening. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open PathWire (Prior)
set_option autoImplicit false

theorem ht3_nonce_write {d s : MachineState} {p : Place} {pr : Prior p d s} {S : OpenScan}
    {t : Top2752 S.toScan} {o : Opened} (w : HeadTrail pr) (z : Blank d)
    (l : Alias29.U2752.Signer.Scan.HT3.Opening.Linked d S t p o) :
    Alias29.U2752.SignerLog.Reader.Write s.mem 137 o.nonce := by
  refine ⟨s.mem, ?_, rfl, rfl, rfl⟩
  have e := w.nonce_value z 3
  have e2 := l.path.nonce
  exact e.trans (by simpa [nonces] using e2)

#print axioms ht3_nonce_write
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
