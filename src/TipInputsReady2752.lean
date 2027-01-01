import ReaderInstalledRoute2752
import ReaderFieldsRetained2752

/-!
# Entry 30 (`8.2.5.4.2.3`): `TipInputs`

Definitional equivalence for the four nonces and four leaf quotients on
`Retained.reads` (`ReadPathFields2752.md`).
-/

set_option autoImplicit false

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Retained)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Attached.Route.HeadTrail (nonces labels)
open _root_.Uniform2752.CountScreen (newCT)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed

section
variable {x : Paid} {d w z s i : MachineState}

theorem Ready2752.TipInputs.checked
    (r : Retained x d w z s i) (v : Values) :
    ((∀ j, v.nonce j = r.reads.nonce j) ∧
      (∀ j, v.leaf j = r.reads.leaf j)) ↔
    ((∀ j, v.nonce j = (nonces r.pr j).toNat) ∧
      (∀ j, v.leaf j = labels r.pr j / newCT j.val)) :=
  Iff.rfl

end

#print axioms Ready2752.TipInputs.checked
