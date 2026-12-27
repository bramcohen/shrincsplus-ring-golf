import SignHT3OpenPath
import SignOwnerPathInputs

/-! Statement and proofs; built by the lead before landing.

The top siblings of the path are bounded by the opening itself: each node read from the decoded
state is the value of a label of the linked opening path, which is below `131 * 2^120`. The bound
on the whole path therefore needs only the lower and owner siblings. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open Uniform2752.Visit.HT3 (OpenScan Opened)
open Alias29.U2752.Top (Top2752)
open HT3 (value)
open Lower (Pairs)
open PathWire (profile owner ownerRow observed ownerStart count topCount topNode lowerNode ownerNode)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem top_node_bound {s : MachineState} {S : OpenScan} {t : Top2752 S.toScan} {p : Place}
    {o : Opened} (h : HT3.Opening.Linked s S t p o) {q : Nat} (hq : q < topCount (profile p)) :
    value (topNode p s q).1 (topNode p s q).2 < 131 * 2^120 := by
  have count := PathWire.top_count p
  have take := h.path.read (topCount (profile p) - q) (by omega)
  unfold PathWire.topNode PathWire.words
  rw [show topCount (profile p) - (q+1) + 1 = topCount (profile p) - q by omega]
  exact take.read.trans_lt take.bound

namespace Attached.Route.Records
variable {p : Place} {a : BitVec 256} {old d s : MachineState}

theorem bounded_of_linked (f : Records p a old d s) {S : OpenScan} {t : Top2752 S.toScan}
    {o : Opened} (h : HT3.Opening.Linked f.prior.earlier.topIn S t p o)
    (lowerOk : ∀ l q, q < PathWire.count (PathWire.profile p) l →
      value (PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l) q).1
        (PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l) q).2 <
          131 * 2^120)
    (ownerOk : ∀ q, q ≤ OwnerPath.top (PathWire.owner (PathWire.profile p)) →
      value (PathWire.ownerNode (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
          (PathWire.observed (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p)) s) s q).1
        (PathWire.ownerNode (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p))
          (PathWire.observed (PathWire.profile p) (PathWire.ownerRow a (PathWire.profile p)) s) s q).2 < 131 * 2^120) :
    f.Bounded := by
  refine f.bounded_iff.mpr ?_
  intro i x src
  rcases src with ⟨q,hq,_,rfl⟩ | ⟨l,q,hq,_,rfl⟩ | ⟨q,hq,_,rfl⟩
  · exact top_node_bound h hq
  · exact lowerOk l q hq
  · exact ownerOk q hq

#print axioms bounded_of_linked
end Attached.Route.Records

#print axioms top_node_bound
end Alias29.U2752.Signer.Scan
