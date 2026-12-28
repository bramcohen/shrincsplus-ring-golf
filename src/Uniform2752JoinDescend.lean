import Uniform2752JoinDrive

/-! The actual nonroot seek either finishes its capped list, resumes
a suspended row, reads the completed lengths, or descends lazily. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinState (Frame)
open JoinRecover (Child)
open JoinContinue (Stored AtRow)
open JoinLoop (fieldNat)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {s t u : MachineState} {b : Word} {nx ny cap : Nat} {out : List Pair}
  {ok : Pair → Bool}

theorem cur_eq (s : MachineState) : (field s 28).toNat = fieldNat s 1 := by
  change ((extractWord32 (s.getMem (stateAddr s)) 1).zeroExtend 64).toNat = _
  rw [BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide)]
  rfl

theorem step_eq (s : MachineState) : (field s 24).toNat = fieldNat s 0 := by
  change ((extractWord32 (s.getMem (stateAddr s)) 0).zeroExtend 64).toNat = _
  rw [BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide)]
  rfl

theorem kept_field (h : Kept s t) (eq : t.getReg .x4 = s.getReg .x4) (k : Nat) :
    fieldNat t k = fieldNat s k := by
  simp only [fieldNat,stateAddr,eq,MachineState.getMem,h.mem]

theorem kept_partner (h : Kept s t) (eq : t.getReg .x4 = s.getReg .x4) :
    TopSeek.first t (other t) = TopSeek.first s (other s) := by
  simp only [TopSeek.first,other,field,word,eq,MachineState.getMem,h.mem]

def Dispatch (b : Word) (s t : MachineState) (ok : Pair → Bool)
    (nx ny cap : Nat) (out : List Pair) :=
  (t.pc = loc b (LowerSeek.fullIndex b) ∧ t.getReg .x4 = s.getReg .x4 ∧
    out = Uniform2752.JoinReuse.first ok nx ny cap) ∨
  ∃ v, Kept s v ∧ v.getReg .x4 = s.getReg .x4 ∧ Children v t ∧ out.length < cap ∧
    ((t.pc = loc b 24 ∧ t.getReg .x4 = s.getReg .x4 ∧
       AtRow t ok nx ny cap (fieldNat s 0) out) ∨
     (fieldNat s 1 = 0 ∧
       ((batch s = true ∧ t.pc = loc b 55 ∧ t.getReg .x4 = s.getReg .x4) ∨
        (batch s = false ∧ t.pc = b ∧ t.getReg .x4 = draw v))))

theorem dispatch (site : LowerSeek.Site b) (pc : s.pc = b) (span : Span (s.getReg .x4) 64)
    (nr : root s = false) (node : tip s = false)
    (size : out.length ≤ cap) (stop : full s = true ↔ out.length = cap)
    (st : Stored s ok nx ny cap (TopSeek.first s (other s)).toNat out) :
    ∃ t cost, Steps Signer.image s cost cost t ∧ Kept s t ∧ Dispatch b s t ok nx ny cap out := by
  obtain ⟨v,path,next,frame,keep⟩ := site.seek pc span
  rw [LowerSeek.seekPC,nr,if_neg (by decide)] at next
  by_cases done : full s = true
  · rw [if_pos done] at next
    exact ⟨v,_,path,keep,.inl ⟨next,frame,Frame.full st (stop.mp done)⟩⟩
  rw [if_neg done,node,if_neg (by decide)] at next
  have room := Nat.lt_of_le_of_ne size (mt stop.mpr done)
  have fit : Span (v.getReg .x4) 64 := frame.symm ▸ span
  have mode : batch v = batch s := by rw [batch,batch,keep.regs .x7 (by decide)]
  by_cases zero : fieldNat s 1 = 0
  · have off : TopSeek.live v = false := by
      have eq : field v 28 = 0 := BitVec.eq_of_toNat_eq (by
        rw [cur_eq,kept_field keep frame,zero];rfl)
      rw [TopSeek.live,eq];rfl
    obtain ⟨t,go,here,ch⟩ := site.shared.join next fit
    refine ⟨t,_,path.trans go,keep.trans ch.toKept,.inr ⟨v,keep,frame,ch,room,.inr ⟨zero,?_⟩⟩⟩
    have reg := ch.frame
    cases flag : batch s with
    | false =>
      simp only [joinPC,off,mode,flag,Bool.false_eq_true,if_false,Bool.false_or] at here reg
      exact .inr ⟨rfl,by simpa [loc] using here,reg⟩
    | true =>
      simp only [joinPC,off,mode,flag,Bool.false_eq_true,if_false,if_true,Bool.false_or] at here reg
      exact .inl ⟨rfl,here,reg.trans frame⟩
  · have parked : Stored v ok nx ny cap (TopSeek.first v (other v)).toNat out := by
      unfold Stored
      rw [kept_partner keep frame,kept_field keep frame,kept_field keep frame]
      exact st
    have nz : fieldNat v 1 ≠ 0 := by rw [kept_field keep frame];exact zero
    obtain ⟨t,go,here,ch,atRow⟩ := JoinContinue.live_start site next fit parked nz
    have active : TopSeek.live v = true := bne_iff_ne.mpr (by
      intro e
      exact nz (by rw [← cur_eq,e];rfl))
    rw [kept_field keep frame] at atRow
    exact ⟨t,_,path.trans go,keep.trans ch.toKept,.inr ⟨v,keep,frame,ch,room,
      .inl ⟨here,by rw [ch.frame,active];simp [frame],atRow⟩⟩⟩

#print axioms dispatch
end Alias29.U2752.JoinPick
