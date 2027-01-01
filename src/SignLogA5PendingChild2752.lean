import SignLogA5DescriptorReach2752
import SignLogCapPairCut2752
import SignLogOwnerRootTag2752

/-! See SignLogA5PendingChild2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.LogRows (rootTag)
open Uniform2752.JoinLabel (divisor Fits)
open TopHash (modulus residue mid)
open HT3.Matched (Table)
variable {A c : ℕ → ℕ} {a : BitVec 256} {m : ℕ}

def childTag (a : BitVec 256) := rootTag (a.extractLsb' 0 64)

theorem childResidue (a : BitVec 256) : a.toNat % 2^120 % 128 = (childTag a).val := by
  unfold childTag rootTag
  change a.toNat % 2^120 % 128 = (a.extractLsb' 0 64).toNat % 128
  rw [BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_zero]
  omega

theorem childIndex (eq : modulus s = divisor 128) (a : BitVec 256) :
    residue (modulus s) (a.extractLsb' 0 64) (mid a) = BitVec.ofNat 64 (childTag a).val := by
  have fit : Fits 128 := by unfold Fits; decide
  apply BitVec.eq_of_toNat_eq
  rw [eq,TopHash.residue_eq fit,childResidue,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((childTag a).isLt.trans (by decide : 128 < 2^64))]

theorem Layout.childTable (f : Layout h A c s) (ptr : s.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j)
    (root : word s (framePtr 1) 12 = divisor 128) : Table s (c j) 128 := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 < j := by omega
  have hi : j < h.count := by omega
  obtain ⟨_,table⟩ := f.inv.table lo hi ptr room
  refine ⟨table.space,table.before,table.aligned,table.count,by unfold Fits; decide,?_⟩
  rw [modulus,f.parent lo hi ptr,show j/2 = 1 by omega]
  exact root

theorem Descriptors.childTables {L : Finset (Slot h)} (f : Descriptors h p s t)
    (a : Book A c L s t) (left : s.getReg .x4 = framePtr j) (right : t.getReg .x4 = framePtr j)
    (child : j = 2 ∨ j = 3) (room : endAt s j < limitAt s j) :
    Table s (c j) 128 ∧ Table t (c j) 128 := by
  have size : 3 < h.count := by cases h <;> decide
  have lo : 1 ≤ j := by omega
  have hi : j < 2*h.count := by omega
  refine ⟨a.left.childTable left child room f.root,a.right.childTable right child ?_
    ((f.divisors 1 le_rfl (by omega)).trans f.root)⟩
  rw [f.limits j lo hi,a.frames.finish lo hi]
  exact room

#print axioms childResidue
#print axioms childIndex
#print axioms Layout.childTable
#print axioms Descriptors.childTables
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
