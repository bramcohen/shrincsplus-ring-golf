import Uniform2752JoinRawExecute

/-! Resume the stored physical suffix, or ask for the next child. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open JoinContinue (Stored AtRow)
open JoinLoop (fieldNat)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

variable {s t : MachineState} {b : Word} {nx ny cap : Nat} {out : List Pair}
  {ok : Pair → Bool}

def RawCursor (s : MachineState) (nx ny : Nat) :=
  fieldNat s 1 ≠ 0 → ∃ k n, fieldNat s 1 = (TopSeek.first s (other s)).toNat + 32*k ∧
    k+n = Uniform2752.JoinPartner.width nx ny (fieldNat s 0)

theorem raw_open (site : LowerSeek.Site b) (pc : s.pc = b) (span : Span (s.getReg .x4) 64)
    (go : root s = true ∨ (full s = false ∧ tip s = false)) (mode : batch s = false)
    (st : RawCursor s nx ny) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ Kept s t ∧
      ((fieldNat s 1 = 0 ∧ t.pc = b ∧ t.getReg .x4 = draw s) ∨
       (fieldNat s 1 ≠ 0 ∧ t.getReg .x4 = s.getReg .x4 ∧ RawHave b t nx ny)) := by
  obtain ⟨v,path,next,frame,keep⟩ := site.seek pc span
  have six : LowerSeek.seekPC b s = 6 := by
    rcases go with rootEq | ⟨room,node⟩
    · simp [LowerSeek.seekPC,rootEq]
    · simp [LowerSeek.seekPC,room,node]
  rw [six] at next
  have fit : Span (v.getReg .x4) 64 := frame.symm ▸ span
  by_cases zero : fieldNat s 1 = 0
  · have off : TopSeek.live v = false := by
      have eq : field v 28 = 0 := BitVec.eq_of_toNat_eq (by
        rw [cur_eq,kept_field keep frame,zero];rfl)
      rw [TopSeek.live,eq];rfl
    have flag : batch v = false := by rw [batch,keep.regs .x7 (by decide)];exact mode
    obtain ⟨t,step,here,ch⟩ := site.shared.join next fit
    have reg := ch.frame
    simp only [joinPC,off,flag,Bool.false_eq_true,if_false,Bool.false_or] at here reg
    have dx := (child_regs keep frame ch).1
    exact ⟨t,_,path.trans step,keep.trans ch.toKept,
      .inl ⟨zero,by simpa [loc] using here,reg.trans (ch.drawn.symm.trans dx)⟩⟩
  · have nz : fieldNat v 1 ≠ 0 := by rw [kept_field keep frame];exact zero
    obtain ⟨t,step,here,ch⟩ := site.shared.join next fit
    have active : TopSeek.live v = true := bne_iff_ne.mpr (by
      intro e
      exact nz (by rw [← cur_eq,e];rfl))
    rw [joinPC,if_pos active] at here
    have eq : t.getReg .x4 = v.getReg .x4 := by rw [ch.frame,active];simp
    have fields (n : Nat) : field t n = field v n := by
      simp only [field,word,eq,MachineState.getMem,ch.mem]
    refine ⟨t,_,path.trans step,keep.trans ch.toKept,.inr ⟨zero,eq.trans frame,
      here,?_,?_,?_,by rw [ch.bit,ch.step],?_⟩⟩
    · rw [ch.drawn,draw,draw,fields,fields]
    · rw [ch.partner,other,other,fields,fields]
    · rw [ch.step,kept_field ch.toKept eq,step_eq]
    · obtain ⟨k,n,atCur,len⟩ := st zero
      refine ⟨k,n,?_,?_⟩
      · rw [ch.cursor,cur_eq,kept_field keep frame,atCur,startAt,ch.partner,
          ← kept_partner keep frame]
        simp only [TopSeek.first,MachineState.getMem,ch.mem]
      · rw [kept_field ch.toKept eq,kept_field keep frame];exact len

#print axioms raw_open
end Alias29.U2752.JoinPick
