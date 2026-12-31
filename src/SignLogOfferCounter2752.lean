import SignLogOfferHalf2752
import SignUpperCallback
import StepsVerificationPaths

/-! See docs/reduction/SignLogOfferBody2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.OfferPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer

open TargetStages (stop)
open PathWindow (Quiet slice slice_at slice_run)
open Alias29.U2752.Signer.OfferZero (program region at_region)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} (z : Signer.Scan.Attached.Layer)


open HT0Screen UpperScreen
variable {entry : MachineState} {i : Nat} {l : UpperScreen.Layer}

theorem Travel.of_eq {z : Signer.Scan.Attached.Layer} {k n c d : Nat}
    (a : Travel z s n c t) (hn : n = k) (hc : c = d) : Travel z s k d t := by
  subst k d
  exact a

theorem initCount {n c : Nat} (pc : s.pc = entryPC l)
    (run : Steps program s n c t) (le : n ≤ 5) : Travel z s n c t := by
  refine moved z (count := 5) (p := entryPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem nextDigit {n c : Nat} (pc : s.pc = countPC l)
    (run : Steps program s n c t) (le : n ≤ (turnCost l)) : Travel z s n c t := by
  refine moved z (count := (turnCost l)) (p := countPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

theorem lastCount {n c : Nat} (pc : s.pc = checkPC l)
    (run : Steps program s n c t) (le : n ≤ 2) : Travel z s n c t := by
  refine moved z (count := 2) (p := checkPC l) run ?_ ?_ ?_ le
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩
  · rw [pc]; cases l <;> decide +kernel

private structure Cur (l : Layer) (entry : MachineState) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = if i < UpperScreen.size l then countPC l else checkPC l
  ptr : s.getReg .x13 = word (0x42000+8*i)
  acc : s.getReg .x14 = word (countBelow l (digits entry) i)
  bound : s.getReg .x15 = word (top l)
  left : s.getReg .x16 = word (UpperScreen.size l-i)
  saved : Restored entry s

private theorem step (cur : Cur l entry i s) (hi : i < UpperScreen.size l) :
    ∃ t, Travel z s (turnCost l) (turnCost l) t ∧ Cur l entry (i+1) t := by
  have len := size_le l
  have dec : word (UpperScreen.size l-i) + 18446744073709551615 = word (UpperScreen.size l-(i+1)) := by
    rw [show UpperScreen.size l-i = UpperScreen.size l-(i+1)+1 by omega,add_word,BitVec.add_assoc]
    exact BitVec.add_zero _
  have eq : word (UpperScreen.size l-(i+1)) = 0 ↔ UpperScreen.size l ≤ i+1 := by
    rw [BitVec.toNat_eq,nat_word (by omega),show (0 : Word).toNat = 0 from rfl]
    omega
  have ok : accessValid (s.getReg .x13) 8 = true := by
    rw [cur.ptr]
    apply accessValid_of_nat
    · rw [nat_word (by omega),MEMORY_BYTES]
      omega
    · rw [nat_word (by omega)]
      omega
  obtain ⟨t,r,out⟩ := turn l (cur.pc.trans (if_pos hi)) ok
  have r := nextDigit z (cur.pc.trans (if_pos hi)) r le_rfl
  refine ⟨_,r,⟨?_,?_,?_,out.top.trans cur.bound,?_,
    ⟨out.link.trans cur.saved.link,out.base.trans cur.saved.base,
      fun a => (out.mem a).trans (cur.saved.mem a)⟩⟩⟩
  · rw [out.pc,cur.left,dec]
    simp only [bne_iff_ne,ne_eq,eq,not_le]
  · rw [out.ptr,cur.ptr,show (8 : Word) = word 8 from rfl,← add_word,
      Nat.mul_succ,Nat.add_assoc]
  · rw [out.acc,cur.acc,cur.ptr,cur.left,cur.bound,cur.saved.mem,countBelow,
      add_word (countBelow l (digits entry) i)]
    have bound : top l < 2^64 := by cases l <;> decide
    have digitWord : word (digits entry i) = entry.getMem (word (0x42000+8*i)) :=
      by simp [word,digits,digit]
    simp only [sample,digitWord,BitVec.ult,decide_eq_true_eq,nat_word bound]
    split <;> rfl
  · rw [out.left,cur.left,dec]

private theorem walk (l : Layer) (pc : entry.pc = entryPC l) (n : Nat) (hn : n ≤ UpperScreen.size l) :
    ∃ t, Travel z entry (5+turnCost l*n) (5+turnCost l*n) t ∧ Cur l entry n t := by
  induction n with
  | zero =>
    obtain ⟨t,r,here,save,ptr,acc,bound,left⟩ := beginCount l pc
    exact ⟨_,initCount z pc r le_rfl,⟨here.trans (if_pos (by cases l <;> decide)).symm,ptr,acc,bound,left,save⟩⟩
  | succ n ih =>
    obtain ⟨s,r,cur⟩ := ih (by omega)
    obtain ⟨t,q,next⟩ := step z cur hn
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ⟨_,r.trans q,next⟩

theorem countScreen (l : Layer) (pc : entry.pc = entryPC l) :
    ∃ t, Travel z entry (startCost l) (startCost l) t ∧ Restored entry t ∧
      t.getReg .x13 = word (0x420a8+8*extra l) ∧
      t.pc = if countBelow l (digits entry) (UpperScreen.size l) < UpperScreen.size l - 2 then refusePC l else resetPC l := by
  obtain ⟨s,r,cur⟩ := walk z l pc (UpperScreen.size l) le_rfl
  obtain ⟨t,q,keep,here⟩ := checkCount l (cur.pc.trans (if_neg (Nat.lt_irrefl _)))
  have q := lastCount z (cur.pc.trans (if_neg (Nat.lt_irrefl _))) q le_rfl
  refine ⟨_,r.trans q,⟨keep.link.trans cur.saved.link,keep.base.trans cur.saved.base,
    fun a => (keep.mem a).trans (cur.saved.mem a)⟩,?_,?_⟩
  · rw [keep.ptr,cur.ptr,show 0x42000+8*UpperScreen.size l = 0x420a8+8*extra l by unfold UpperScreen.size; omega]
  · have := count_le l (digits entry) (UpperScreen.size l)
    have len := size_le l
    rw [here,cur.acc,nat_word (by omega)]

#print axioms step
#print axioms walk
#print axioms countScreen
end Alias29.U2752.SignerLog.Scan.OfferPath
