import SignOwnerThirdRevisit
import SignCachedParent
import SignPathStrip

/-! Statement and proofs; built by the lead before landing.

A menu record of the owner tip holds the two limbs of the parent of its root, so the two words that
the path of the signer reads at the record are the parent as a number, below the radix bound of a
node. The two records of the retained pair of the third menu both have this value. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Stores
open Owner (Height)
set_option autoImplicit false

theorem MenuRecord.value_eq {s : MachineState} {ptr : Word} {a : BitVec 256}
    (r : MenuRecord s ptr a) :
    HT3.value (PathWire.words s ptr).1 (PathWire.words s ptr).2 = (PathMerge.parent a).toNat := by
  unfold PathWire.words
  dsimp only
  rw [r.low, r.high]
  exact Cached.value_parent a

theorem MenuRecord.value_lt {s : MachineState} {ptr : Word} {a : BitVec 256}
    (r : MenuRecord s ptr a) :
    HT3.value (PathWire.words s ptr).1 (PathWire.words s ptr).2 < 131 * 2^120 := by
  rw [r.value_eq]
  exact Cached.parent_lt a

theorem ThirdPair.left_value {h : Height} {q : Hash} {t : MachineState} (p : ThirdPair h q t) :
    ∃ a, HT3.value (PathWire.words t (thirdRecord h)).1 (PathWire.words t (thirdRecord h)).2 =
      (PathMerge.parent a).toNat ∧
      HT3.value (PathWire.words t (thirdRecord h)).1 (PathWire.words t (thirdRecord h)).2 <
        131 * 2^120 := by
  obtain ⟨s, u, _, r⟩ := p.left
  exact ⟨_, r.value_eq, r.value_lt⟩

theorem ThirdPair.right_value {h : Height} {q : Hash} {t : MachineState} (p : ThirdPair h q t) :
    ∃ a, HT3.value (PathWire.words t h.rightRecord).1 (PathWire.words t h.rightRecord).2 =
      (PathMerge.parent a).toNat ∧
      HT3.value (PathWire.words t h.rightRecord).1 (PathWire.words t h.rightRecord).2 <
        131 * 2^120 := by
  obtain ⟨y, k, r, _, m⟩ := p.right
  exact ⟨_, m.value_eq, m.value_lt⟩

#print axioms MenuRecord.value_eq
#print axioms MenuRecord.value_lt
#print axioms ThirdPair.left_value
#print axioms ThirdPair.right_value
end Alias29.U2752.Signer.Scan.Attached.Route
