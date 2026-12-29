import Uniform2752JoinBatchOpen
import Uniform2752JoinBatchGeometry

/-! Scan a physical batch row. A missing draw advances STEP without
reading a slot. A hit produces indices in both saved prefixes. -/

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

theorem updated_before {c : Nat} (post : Updated r t a c)
    (keep : Kept s r) (frame : r.getReg .x4 = s.getReg .x4) : Updated s t a c := by
  refine ⟨keep.regs.trans post.regs (fun _ h => h) (fun _ h => h),
    post.frame.trans frame,?_,post.step,post.cur⟩
  intro p hp
  rw [post.keep p (by rwa [stateAddr,frame]),MachineState.getMem,keep.mem]
  rfl

theorem batch_scan (site : LowerSeek.Site b) (pc : s.pc = b)
    (span : Span (s.getReg .x4) 64) (nr : root s = false) (node : tip s = false)
    (mode : batch s = true) (st : RawCursor s nx ny)
    (left : Completed s (field s 16) u nx) (right : Completed s (field s 16+64) v ny)
    (fit : fieldNat s 0+1 < 2^32) :
    ∃ t c, Steps Signer.image s c c t ∧
      ((t.pc = loc b (LowerSeek.fullIndex b) ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4) ∨
       (full s = false ∧ (fieldNat s 0 < nx+ny ∨ fieldNat s 1 ≠ 0) ∧
        RawExit b s t u v nx ny (fieldNat s 0))) := by
  obtain ⟨geo,dx,py⟩ := batch_geometry left right mode (by omega)
  obtain ⟨r,c,go,keep,reg,done|⟨free,more,h⟩⟩ := batch_open site pc span nr node mode st geo
  · exact ⟨r,_,go,.inl ⟨done,keep,reg⟩⟩
  have p : Span (r.getReg .x8) 64 := by rw [h.partner];exact geo.partner
  have d : Span (r.getReg .x9) 64 := by rw [h.drawn];exact geo.draw
  have f : Span (r.getReg .x4) 64 := by rw [reg];exact span
  by_cases ok : fieldNat s 0/2 < Uniform2752.JoinBounds.draws nx ny (fieldNat s 0)
  · have drawEq : (startAt r .x9).toNat = if fieldNat s 0%2 = 0 then u else v := by
      simpa only [startAt,h.drawn,TopSeek.first,MachineState.getMem,keep.mem] using dx
    have base : (startAt r .x8).toNat = if fieldNat s 0%2 = 0 then v else u := by
      simpa only [startAt,h.partner,TopSeek.first,MachineState.getMem,keep.mem] using py
    obtain ⟨k,n,addr,len⟩ := h.pending
    obtain ⟨t,_,path,_,res⟩ := JoinLoop.run_raw site h.pc f p d h.fields
      (kept_field keep reg 0) fit addr len ok
    refine ⟨t,_,go.trans path,.inr ⟨free,more,?_⟩⟩
    rcases res with ⟨here,w⟩ | ⟨i,lt,here,w,x,y⟩
    · exact .inl ⟨here,updated_before w keep reg⟩
    · rw [base] at w
      exact .inr ⟨k+i+1,by omega,by omega,here,updated_before w keep reg,
        raw_selected h.fields drawEq base addr len lt x y⟩
  obtain ⟨_,z,path,here,row⟩ := JoinRange.absent site h.pc p d h.fields (Nat.le_of_not_lt ok)
  obtain ⟨t,run,next,w,_⟩ := site.shared.advance here (by rw [row.frame];exact f)
  have e := JoinLoop.advance_write w (by rw [row.step];exact h.fields.index) fit
  exact ⟨t,_,(go.trans path).trans run,.inr ⟨free,more,.inl ⟨next,
    updated_before e (keep.trans row.toRow.toKept) (row.frame.trans reg)⟩⟩⟩

#print axioms batch_scan
end Alias29.U2752.JoinPick
