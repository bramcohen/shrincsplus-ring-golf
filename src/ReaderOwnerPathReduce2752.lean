import Uniform2752NonceReachedReads
import Uniform2752NonceOwnerPaths

/-! The ownerPath field of Receipt.PaidCells (Uniform2752NonceReachedCatalog), reduced to the
physical obligations of docs/reduction/TicketPaths2752.md, "Synchronized descent with separate
pointers": a relation R between a left and a right entry at each height, holding at the two
register pairs (first, second), closed under children (down), and giving equal words at the
two nodes' states (proj). No obligation is assumed here; they are the premises of the lemma. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open PathWire (profile observed ownerNode owner)
open OwnerPath (top)
open Lower (children)
noncomputable section
set_option autoImplicit false

namespace ReturnChoice.Source
variable {l r : Receipt}

theorem Receipt.Shared.ownerPathOf (h : l.Shared r) (R : ℕ → Word → Word → Prop)
    (first : R (top (owner (profile l.x.p))) (l.v.getReg .x17) (r.v.getReg .x17))
    (second : R (top (owner (profile l.x.p))) (l.v.getReg .x18) (r.v.getReg .x18))
    (down : ∀ j < top (owner (profile l.x.p)), ∀ a b, R (j+1) a b →
      R j (children l.v a).1 (children r.v b).1 ∧ R j (children l.v a).2 (children r.v b).2)
    (proj : ∀ j ≤ top (owner (profile l.x.p)), ∀ a b, R j a b →
      PathWire.words l.i a = PathWire.words r.i b) :
    ∀ j, j ≤ top (owner (profile l.x.p)) → l.ownNode j = r.ownNode j := by
  intro j _
  unfold Receipt.ownNode PathWire.ownerNode
  rw [← h.row, ← h.place]
  have le : top (owner (profile l.x.p)) - j ≤ top (owner (profile l.x.p)) := Nat.sub_le _ _
  exact proj _ le _ _
    (PathWire.related_observed _ _ _ _ R first second down _ le).2

/-- The same reduction with the obligation stated on pointer paths: equal words at the two
offer-end states for every path of length 1 to top + 1 from the register pairs. -/
theorem Receipt.Shared.ownerPathOfWords (h : l.Shared r)
    (same : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ top (owner (profile l.x.p)) + 1 →
      PathWire.words l.i (OwnerRead.ptr l.v w) = PathWire.words r.i (OwnerRead.ptr r.v w)) :
    ∀ j, j ≤ top (owner (profile l.x.p)) → l.ownNode j = r.ownNode j := by
  intro j le
  unfold Receipt.ownNode
  rw [← h.row, ← h.place]
  exact OwnerRead.pairedWords _ _ _ _ _ _ same j le

#print axioms Receipt.Shared.ownerPathOf
#print axioms Receipt.Shared.ownerPathOfWords

end ReturnChoice.Source
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
