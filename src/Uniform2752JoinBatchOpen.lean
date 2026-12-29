import Uniform2752JoinRawOpen
import Uniform2752JoinResume

/-! Physical recovery dispatch. A saved cursor skips the total-length
test. A fresh cursor may find both children exhausted. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPartner (width)
open JoinLoop (fieldNat Updated)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {s t r : MachineState} {b : Word} {nx ny a u v : Nat}

structure BatchReady (b : Word) (s t : MachineState) (nx ny : Nat) : Prop where
  pc : t.pc = loc b 24
  drawn : t.getReg .x9 = draw s
  partner : t.getReg .x8 = other s
  fields : JoinRange.Fields t nx ny (fieldNat s 0)
  pending : ∃ k n, (t.getReg .x16).toNat = (startAt t .x8).toNat + 32*k ∧
    k+n = width nx ny (fieldNat s 0)

theorem batch_open (site : LowerSeek.Site b) (pc : s.pc = b)
    (span : Span (s.getReg .x4) 64) (nr : root s = false) (node : tip s = false)
    (mode : batch s = true) (st : RawCursor s nx ny)
    (geo : Geometry s (draw s) (other s) nx ny (fieldNat s 0)) :
    ∃ t c, Steps Signer.image s c c t ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      (t.pc = loc b (LowerSeek.fullIndex b) ∨ (full s = false ∧ (fieldNat s 0 < nx+ny ∨ fieldNat s 1 ≠ 0) ∧ BatchReady b s t nx ny)) := by
  obtain ⟨r,path,next,frame,keep⟩ := site.seek pc span
  rw [LowerSeek.seekPC,nr,if_neg (by decide)] at next
  cases flag : full s
  case true =>
    rw [flag,if_pos rfl] at next
    exact ⟨r,_,path,keep,frame,.inl next⟩
  simp only [flag,node,Bool.false_eq_true,if_false] at next
  obtain ⟨t,go,here,ch⟩ := site.shared.join next (by rw [frame];exact span)
  have on : batch r = true := by rw [batch,keep.regs .x7 (by decide)];exact mode
  have reg : t.getReg .x4 = s.getReg .x4 := by simp [ch.frame,on,frame]
  have old := keep.trans ch.toKept
  obtain ⟨dx,py,step,bit⟩ := child_regs keep frame ch
  have fields := geo.fields old dx py step bit
  by_cases active : TopSeek.live r = true
  · rw [joinPC,if_pos active] at here
    have ne : fieldNat s 1 ≠ 0 := by
      intro eq
      have zero : field r 28 = 0 := BitVec.eq_of_toNat_eq (by
        rw [cur_eq,kept_field keep frame,eq];rfl)
      simp [TopSeek.live,zero] at active
    obtain ⟨k,n,addr,len⟩ := st ne
    refine ⟨t,_,path.trans go,old,reg,.inr ⟨rfl,.inr ne,here,dx,py,fields,k,n,?_,len⟩⟩
    rw [ch.cursor,cur_eq,kept_field keep frame,addr,startAt,py]
    simp only [TopSeek.first,MachineState.getMem,old.mem]
  rw [joinPC,if_neg active,if_pos on] at here
  obtain ⟨z,run,jump,row,cur,_⟩ := site.batch_draw here (by rw [py];exact geo.partner)
    (by rw [dx];exact geo.draw)
  refine ⟨z,_,(path.trans go).trans run,old.trans row.toKept,row.frame.trans reg,?_⟩
  split at jump
  · exact .inl jump
  · rename_i more
    have flag' : batch t = true := by rw [batch,old.regs .x7 (by decide)];exact mode
    have len := JoinDraw.total_eq fields flag'
    have eq : done t = true ↔ nx+ny ≤ fieldNat s 0 := by
      simp [done,BitVec.ult,len,fields.index]
    refine .inr ⟨rfl,.inl (Nat.lt_of_not_le (mt eq.mpr more)),jump,row.draw.trans dx,row.other.trans py,JoinDraw.fields fields row,
      0,_,?_,Nat.zero_add _⟩
    simp only [cur,startAt,TopSeek.first,row.other,MachineState.getMem,row.mem,Nat.mul_zero,Nat.add_zero]

#print axioms batch_open
end Alias29.U2752.JoinPick
