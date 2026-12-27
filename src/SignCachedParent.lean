import SignMenuCachedRoot
import PathMergeCode
import SignHT3Divide

/-! Statement and proofs; built by the lead before landing.

The two words of a cached root are the two limbs of the parent of the merge: their value is the
parent as a number, and it is below the radix bound `131 * 2^120` of a node of the owner path. So
the sibling that the path of the signer reads from a cached menu root is a bounded node of the
verifier's parent formula. -/
namespace Alias29.U2752.Signer.Scan.Stores.Cached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 22000

theorem value_parent (a : BitVec 256) :
    HT3.value (low a) (high a) = (PathMerge.parent a).toNat := by
  have h : high a = PathMerge.upper a := rfl
  rw [h, HT3.value, PathMerge.parent, BitVec.toNat_append, Nat.or_comm, Nat.shiftLeft_eq]
  unfold low
  rw [nat_lor_eq_add_of_shift (b := (PathMerge.upper a).toNat)
    (a := (a.extractLsb' 0 64).toNat) (a.extractLsb' 0 64).isLt, Nat.shiftLeft_eq]

theorem parent_lt (a : BitVec 256) : (PathMerge.parent a).toNat < 131 * 2^120 := by
  rw [PathMerge.parent_value]
  have lo := (a.extractLsb' 0 120).isLt
  have r : (a.extractLsb' 128 64).toNat % 131 < 131 := Nat.mod_lt _ (by decide)
  have : ((a.extractLsb' 128 64).toNat % 131) * 2^120 ≤ 130 * 2^120 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem Root.value_eq {g : Args} {a : BitVec 256} {s : MachineState} (r : Root g a s) :
    HT3.value (s.getMem g.dest) (s.getMem (g.dest + 8)) = (PathMerge.parent a).toNat := by
  rw [r.first, r.second]
  exact value_parent a

theorem Root.value_lt {g : Args} {a : BitVec 256} {s : MachineState} (r : Root g a s) :
    HT3.value (s.getMem g.dest) (s.getMem (g.dest + 8)) < 131 * 2^120 := by
  rw [r.value_eq]
  exact parent_lt a

#print axioms value_parent
#print axioms parent_lt
#print axioms Root.value_eq
#print axioms Root.value_lt
end Alias29.U2752.Signer.Scan.Stores.Cached
