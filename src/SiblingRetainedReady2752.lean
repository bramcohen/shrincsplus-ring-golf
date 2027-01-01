import ReaderInstalledRoute2752
import ReaderFieldsRetained2752

/-!
# Entry 29 (`8.2.5.4.2.2`): `SiblingRetained`

Equivalence between matching `sibling r j` and matching the traced observation
`r.o.val j` (`ReadPathFields2752.md`).
-/

set_option autoImplicit false

open RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Retained)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.Routed

section
variable {x : Paid} {d w z s i : MachineState}

theorem Ready2752.SiblingRetained.checked
    (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j, v.siblings.val j = r.o.val j := by
  have eq (j : Fin 36) : r.o.val j = HT3.value (sibling r j).1 (sibling r j).2 :=
    r.source j (sibling r j) (r.pr.earlier.source_at _ _ j)
  constructor
  · intro h j
    exact (h j).trans (eq j).symm
  · intro h j
    exact (h j).trans (eq j)

end

#print axioms Ready2752.SiblingRetained.checked
