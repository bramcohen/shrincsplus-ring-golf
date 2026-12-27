import SignOwnerPrefixFields
import SignHeadSources

/-! Statement and proofs; built by the lead before landing.

The 120 unchanged head slots of the owner prefix are bounded at the right-child entry: the
salt, leaf nonces, opposite quotient and carries by `HeadTrail.fits`, and the initial guard,
unreplaced ring rows and upper leaf reveals by `Earlier`. No winning offer is needed. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752
open Uniform2752.Digest (Place)
open PathWire (Prior)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

variable {old d s entry : MachineState} {p : Place} {pr : Prior p d s}
  {a : BitVec 256} {n b : Nat} {q : Hash}

open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix (Fixed Replaced)

theorem fixed_of_earlier (w : HeadTrail pr) (data : Inputs pr)
    (hit : AttachedEntry entry q old d n b a p)
    (earlier : Earlier (PathWire.profile p) s) : Fixed p s := by
  intro i hi unchanged
  unfold Replaced at unchanged
  by_cases here : i = 0 ∨ 134 ≤ i
  · exact w.fits data hit (PathWire.profile p) i here hi (by omega)
  · exact earlier i (by omega)

#print axioms fixed_of_earlier
end Alias29.U2752.Signer.Scan.Attached.Route.HeadTrail
