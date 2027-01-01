import SignHeadExact
import SignHT3OpenValues
import SignLogReaderFields2752

/-! Statement and proofs; built by the lead before landing.

The fixed field 143 holds the quotient of the first opening sibling. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open PathWire (Prior)
set_option autoImplicit false

theorem ht3_sibling_write {d s : MachineState} {p : Place} {pr : Prior p d s} {S : OpenScan}
    {t : Top2752 S.toScan} {o : Opened} (w : HeadTrail pr) (z : Blank d)
    (l : Alias29.U2752.Signer.Scan.HT3.Opening.Linked d S t p o):
    Alias29.U2752.SignerLog.Reader.Write s.mem 143 ((o.siblings.headD 0).toNat / 55304) := by
  refine ⟨s.mem, ?_, rfl, rfl, rfl⟩
  have e := w.carry_value z 3
  have r := (l.path.read 0 (by have := l.path.length; simp only [HT3.top] at this ⊢; split_ifs at this ⊢ <;> omega)).read
  have h : o.siblings.getD 0 0 = o.siblings.headD 0 := by
    cases o.siblings <;> simp
  rw [h] at r
  refine e.trans ?_
  simp only [labels, divisor]
  change HT3.label d p.2.2.2.val / 55304 = _
  rw [HT3.label, ← r]

#print axioms ht3_sibling_write
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
