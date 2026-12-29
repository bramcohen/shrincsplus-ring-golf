import SignLogSeekWrite2752

/-! See docs/reduction/SignLogSeekRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc Span Kept Write Range stateAddr incWord current clipped slot rowPC rowCost)
variable {l : Layer} {s t u v : MachineState} {n k c : Nat} {h : Hash} {a : Word}

theorem partners_run (d : RowInput s n) (pc : u.pc = loc (seekPC l) 39)
    (p : Kept s u) (ptr : u.getReg .x4 = s.getReg .x4)
    (step : u.getReg .x13 = s.getReg .x13) (side : u.getReg .x14 = s.getReg .x14)
    (cur : u.getReg .x16 = s.getReg .x16) (drawn : u.getReg .x20 = current s)
    (key : u.getReg .x21 = TopSeek.label s (current s)) (limit : u.getReg .x22 = clipped s)
    (active : rowPC s = 38) :
    ∃ t k, Steps (LogHeap.Seek.block l) u k k t ∧ k ≤ 4*n+5 ∧ RowResult l s t n := by
  obtain ⟨_,space,last⟩ := d.active active
  have pos (i : Nat) : slot u i = slot s i := by rw [slot,cur]; rfl
  have label (i : Nat) : TopSeek.label u (slot u i) = TopSeek.label s (slot s i) := by
    rw [pos,TopSeek.label,TopSeek.word,MachineState.getMem,p.mem]
    rfl
  have skip {j : Nat} (no : TopSeek.Skipped u j) : skipLabels s j := by
    intro i hi
    rw [← key,← label]
    exact (no i hi).2
  obtain ⟨t,k,path,bound,miss|hit⟩ :=
    (LogHeap.Seek.shared l).partners (branch_matched l) pc (by rw [ptr]; exact d.frame)
      n (by rw [cur]; exact space) (by rw [cur,limit]; exact last)
  · exact ⟨t,k,path,bound,.inl ⟨.inr (skip miss.1),miss.2.1,prior_inc p ptr step miss.2.2⟩⟩
  obtain ⟨i,small,no,eq,atMatch,w,x,y⟩ := hit
  rw [key,label] at eq
  rw [side,pos,drawn] at x y
  have result := write_before p ptr w
  rw [stateAddr,ptr,MachineState.getMem,p.mem,pos] at result
  exact ⟨t,k,path,bound,.inr ⟨i,small,skip no,eq,atMatch,result,x,y⟩⟩

theorem row_run (d : RowInput s n) (pc : s.pc = loc (seekPC l) 24) :
    ∃ t k, Steps (LogHeap.Seek.block l) s k k t ∧ k ≤ 4*n+20 ∧ RowResult l s t n := by
  obtain ⟨v,pre,here,r⟩ := (LogHeap.Seek.shared l).range pc d.partner d.drawn
  have bound := row_short s
  by_cases active : rowPC s = 38
  · rw [active] at here
    obtain ⟨u,scan,pos,p,ptr,step,side,cur,drawn,key,limit⟩ :=
      (LogHeap.Seek.shared l).scan here (by rw [r.drawPtr]; exact (d.active active).1)
    have tag : u.getReg .x21 = TopSeek.label s (current s) := by
      rw [key,r.drawPtr,TopSeek.label,TopSeek.word,MachineState.getMem,r.mem]
      rfl
    obtain ⟨t,k,path,cap,out⟩ := partners_run d pos (r.toRow.toKept.trans p)
      (ptr.trans r.frame) (step.trans r.step) (side.trans r.side) (cur.trans r.cursor)
      (drawn.trans r.drawPtr) tag (limit.trans r.stop) active
    exact ⟨t,_,(pre.trans scan).trans path,by omega,out⟩
  have jump : rowPC s = 51 := by
    unfold rowPC at active ⊢
    by_cases b : (TopSeek.batch s && TopSeek.long s) = true
    · rw [if_pos b]
    · exact (active (if_neg b)).elim
  rw [jump] at here
  obtain ⟨t,path,pos,out,_⟩ := (LogHeap.Seek.shared l).advance here (by rw [r.frame]; exact d.frame)
  exact ⟨t,_,pre.trans path,by omega,.inl ⟨.inl jump,pos,
    prior_inc r.toRow.toKept r.frame r.step out⟩⟩

theorem seek_row (h : Hash) (d : RowInput s n) (pc : s.pc = loc (seekPC l) 24) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [] ∧
      k ≤ 4*n+20 ∧ RowResult l s t n ∧ LowerFrame s t := by
  obtain ⟨t,k,path,cap,out⟩ := row_run d pc
  obtain ⟨p,q⟩ := seek_trace h path
  refine ⟨t,k,p,q,cap,out,?_⟩
  rcases out with ⟨_,_,w⟩ | ⟨_,_,_,_,_,w,_,_⟩ <;> exact write_frame w d.lo d.hi

end Alias29.U2752.SignerLog.Scan.PathWindow
