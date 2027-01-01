import SignLogRetainedTags2752

/-! See SignLogRetainedReadback2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}

def hdr (l : Layer) (j : ℕ) :=
  LowerFrames.header l j (LowerFrames.origin l j) (LowerFrames.level l j)

def Tagged (l : Layer) (H : Heap) (j : ℕ) (a : Word) (tag : BitVec 32) : Prop :=
  2 ≤ j ∧ j < count l ∧ ∃ k, k < (H.frame j).recs.length ∧
    a = recAddr l j k ∧ (coreAt (H.frame j).recs k).tag = tag

def packedRec (r : Rec) : BitVec 128 := r.hi ++ r.lo

theorem readSlot (real : Realizes l I K s) (view : View s t)
    (lo : 2 ≤ j) (hi : j < count l) (hk : k < (K.frame j).recs.length) :
    let q := coreAt (K.frame j).recs k
    packCell t (recAddr l j k) = packedRec q ∧
    Lower.children t (recAddr l j k) = (q.left.zeroExtend 64,q.right.zeroExtend 64) := by
  have sl : Slot l K j (recAddr l j k) := ⟨lo,hi,k,hk,rfl⟩
  have e := sl.entry real
  have ra := real.recs j lo hi k hk
  rw [List.get_eq_getElem,← List.getD_eq_getElem _ ⟨0,0,0,0,0,0⟩ hk] at ra
  obtain ⟨low,high,next⟩ := view_words real view sl
  constructor
  · rw [packCell,low,high,ra.lo,ra.hi]
    rfl
  · have small := e.2.1
    exact (children_move next).trans (rec_children e.2.2 (by omega) ra)

theorem Extends.operand (ext : Extends H K) (real : Realizes l I K s) (view : View s t)
    (lo : 2 ≤ j) (hi : j < count l) (hk : k < (H.frame j).recs.length) :
    let q := coreAt (H.frame j).recs k
    packCell t (recAddr l j k) = packedRec q ∧ Tagged l K j (recAddr l j k) q.tag ∧
    (recAddr l j k).toNat < 2^32 := by
  obtain ⟨lt,eq⟩ := ext j k hk
  have rd := (readSlot real view lo hi lt).1
  rw [eq] at rd
  exact ⟨rd,⟨lo,hi,k,lt,rfl,congrArg Rec.tag eq⟩,
    rec_small hi (lt.le.trans (real.room j lo hi))⟩

theorem pairCoreValue (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (li ri : ℕ) :
    packedRec (pairCore l I h H li ri) = PathMerge.parent (h (pairQuery l I H li ri)) := by
  change TopHash.high (h (pairQuery l I H li ri)) ++ (h (pairQuery l I H li ri)).extractLsb' 0 64 = _
  rw [TopHash.high,BitVec.or_comm]
  rfl

theorem archivePacket (l : Layer) (I : Inputs) (H : Heap) (li ri : ℕ) :
    pairQuery l I H li ri = TopHash.packet (mergeWords (hdr l H.active) I.tree
      (packedRec (H.leftRec li),packedRec (H.rightRec ri))) := by
  apply congrArg TopHash.packet
  funext n
  match n with
  | 0 | 1 => rfl
  | 2 | 3 | 4 | 5 =>
    simp (disch := decide) [pairWord,mergeWords,packedRec,
      BitVec.extractLsb'_append_eq_of_add_le,BitVec.extractLsb'_append_eq_of_le]
  | _+6 => rfl

theorem Archive.internal (old : Archive l I h K) (hk : k < (K.frame j).recs.length)
    (hj : j < count l / 2) :
    ∃ H s li ri, H.active = j ∧ Extends H K ∧ MatchAt l I H s li ri ∧
      (H.leftRec li).tag = (H.rightRec ri).tag ∧
      coreAt (K.frame j).recs k = pairCore l I h H li ri := by
  obtain ⟨H,s,act,_,ext,⟨tip,_⟩|⟨u,v,m,eq,same⟩⟩ := old j k hk
  · have := tip.tip
    omega
  · exact ⟨H,s,u,v,act,ext,m,eq,same⟩

theorem Archive.tagValue (old : Archive l I h K) (real : Realizes l I K s) (view : View s t)
    (atSlot : Tagged l K j a tag) (hj : j < count l / 2) :
    StoredTag (packCell t a) (LogHeap.modulus l (j/2)) tag.toNat := by
  obtain ⟨lo,hi,k,hk,rfl,rfl⟩ := atSlot
  obtain ⟨H,b,u,v,rfl,_,m,_,eq⟩ := old.internal hk hj
  have pos := m.pmod
  have small : LogHeap.modulus l (H.active / 2) ≤ 2^19 := (fits_of_pos pos).2.1
  rw [(readSlot real view lo hi hk).1,eq,pairCoreValue]
  refine ⟨_,rfl,?_⟩
  let n := (h (pairQuery l I H u v)).toNat % 2^120
  change (BitVec.ofNat 32 (n % LogHeap.modulus l (H.active / 2))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lt_of_lt_of_le
    (Nat.mod_lt n (Nat.pos_of_ne_zero pos)) (by omega : LogHeap.modulus l (H.active / 2) ≤ 2^32))]

#print axioms hdr
#print axioms Tagged
#print axioms packedRec

#print axioms readSlot
#print axioms Extends.operand
#print axioms pairCoreValue
#print axioms archivePacket
#print axioms Archive.internal
#print axioms Archive.tagValue
end Alias29.U2752.LogHeap.Logical.Traverse
end
