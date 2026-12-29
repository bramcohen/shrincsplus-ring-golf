import SignLogHT3RecordMove2752
import HT3MatchedFields2752

/-! See docs/reduction/SignLogHT3RecordInsert2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {s t u entry : MachineState} {j n m k : Nat} {b : Word} {a : BitVec 256}

private theorem retained (h : Matched.Table s n m) (out : Matched.Inserted b s t a n m)
    (lt : k < n) :
    t.getMem (Matched.old s k+16) = s.getMem (Matched.old s k+16) := by
  obtain ⟨v,f,done⟩ := out.scan
  obtain ⟨r,data,pos,e⟩ := f.saved
  obtain ⟨y,result,_,mem⟩ := done.scan
  have count := h.count
  have hi := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have before := h.before
  have small : MEMORY_BYTES < 2^64 := by decide
  have atOld := h.old lt
  have width : (16 : Word).toNat = 16 := rfl
  have top : (24 : Word).toNat = 24 := rfl
  have addr : (Matched.old s k+16).toNat = (start s).toNat+32*k+16 := by
    rw [BitVec.toNat_add_of_lt (by omega),atOld,width]
  rw [mem _ (by rw [f.frame]; exact ne_of_apply_ne BitVec.toNat (by omega))]
  have orig : v.getMem (Matched.old s k+16) = s.getMem (Matched.old s k+16) := by
    rw [e.mem _ (by rw [pos]; omega),data.mem _ (.inr (by omega))]
  rcases result with ⟨_,_,same⟩ | ⟨l,live,_,_,_,mark⟩
  · rw [same,orig]
  have old := f.layout.slot_bound live
  rw [f.cursor] at old
  have newNe : Matched.old s k+16 ≠ slot s + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  have oldNe : Matched.old s k+16 ≠ TopTwins.slot v l + 24 := by
    intro eq
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at addr
    omega
  rw [mark,f.record,if_neg newNe,if_neg oldNe,orig]

theorem table_words (frameEq : s.getReg .x4 = frame j) :
    (start s).toNat = listStart s j ∧ (slot s).toNat = listEnd s j := by
  have lo : listStart s j < 2^32 := (extractWord32 _ _).isLt
  have hi : listEnd s j < 2^32 := (extractWord32 _ _).isLt
  unfold start slot
  rw [frameEq]
  simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
  exact ⟨Nat.mod_eq_of_lt (show listStart s j < 2^64 by omega),
    Nat.mod_eq_of_lt (show listEnd s j < 2^64 by omega)⟩

def Children (s : MachineState) (j : Nat) : Prop :=
  InList s (2*j) (s.getReg .x17) ∧ InList s (2*j+1) (s.getReg .x18)

private theorem restore {x p : Word} {i : Nat} (eq : extractWord32 x i = p.truncate 32)
    (hit : InList s k p) : Signer.SaveTop.ptr x i = p := by
  have lt : listEnd s k < 2^32 := (extractWord32 _ _).isLt
  obtain ⟨r,addr,le⟩ := hit
  apply BitVec.eq_of_toNat_eq
  rw [Signer.SaveTop.ptr,eq,BitVec.zeroExtend,BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : p.toNat < 2^32),
    Nat.mod_eq_of_lt p.isLt]

theorem inserted_links (v : Live entry s j) (move : Move s t j)
    (frameEq : s.getReg .x4 = frame j) (h : Matched.Table s n m)
    (out : Matched.Inserted b s t a n m) (pair : Children s j) : Links t j := by
  have lo := move.lo
  have hi := move.hi
  obtain ⟨startEq,endEq⟩ := table_words frameEq
  have endNew := (table_words (s := t) ((out.regs _ (by decide)).trans frameEq)).2.symm.trans out.endEq
  have same := move.start j lo (by omega)
  have count := h.count
  intro p hp side hs
  obtain ⟨i,addr,le⟩ := hp
  have top : listEnd t j < 2^32 := (extractWord32 _ _).isLt
  apply move.toGrowth.extend (by omega) (by omega)
  by_cases prior : i < n
  · have eq : p = Matched.old s i := BitVec.eq_of_toNat_eq (by rw [h.old prior]; omega)
    have old : InList s j p := ⟨i,by omega,by omega⟩
    have unchanged : t.getMem (p+16) = s.getMem (p+16) := by
      rw [eq]; exact retained h out prior
    rw [unchanged]
    exact v.links j lo (by omega) p old side hs
  have eq : p = slot s := BitVec.eq_of_toNat_eq (by omega)
  rw [eq]
  have stored := (Matched.Inserted.fields h out).1
  rcases (show side = 0 ∨ side = 1 by omega) with rfl|rfl
  · rw [restore stored.left pair.1]; exact pair.1
  · rw [restore stored.right pair.2]; exact pair.2

#print axioms table_words
#print axioms inserted_links
end Alias29.U2752.SignerLog.HT3Walk.Bank
