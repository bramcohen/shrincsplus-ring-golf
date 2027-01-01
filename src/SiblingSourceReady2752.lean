import ReaderInstalledRoute2752
import ReaderFieldsRetained2752

/-!
# Entry 28 (`8.2.5.4.2.1`): `SiblingSource`

Equivalence between matching `sibling r j` and matching every `Source` witness
for ordinary siblings (`ReadPathFields2752.md`).
-/

set_option autoImplicit false

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.Signer.Scan.PathWire (profile observed)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Retained)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed

section
variable {x : Paid} {d w z s i : MachineState}

theorem Ready2752.SiblingSource.checked
    (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j u, r.pr.earlier.Source x.rowIndex (observed (profile x.p) x.rowIndex s) j u →
      v.siblings.val j = HT3.value u.1 u.2 := by
  constructor
  · intro h j u hu
    have eq : sibling r j = u := r.pr.earlier.source_eq hu
    rw [← eq]
    exact h j
  · intro h j
    exact h j (sibling r j) (r.pr.earlier.source_at _ _ j)

end

#print axioms Ready2752.SiblingSource.checked
