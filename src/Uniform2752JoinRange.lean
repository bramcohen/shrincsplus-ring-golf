import SignLowerSeek
import Uniform2752JoinBounds

/-! At have (24) a missing batch draw goes straight to advance. Otherwise
the label load at 38 is safe and the partner interval at 39 has exactly
the suffix length given by the completed row and the stored cursor. -/

namespace Alias29.U2752.JoinRange
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPartner TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {s : MachineState} {base : Word} {nx ny a k n : Nat}

abbrev Fields (s : MachineState) (nx ny a : Nat) :=
  Uniform2752.JoinBounds.Input (batch s) (s.getReg .x13) (s.getReg .x14)
    (startAt s .x9) (startAt s .x8) (complete s .x9) (complete s .x8) nx ny a

theorem absent (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (h : Fields s nx ny a) (miss : Uniform2752.JoinBounds.draws nx ny a ≤ a/2) :
    width nx ny a = 0 ∧
    ∃ t, Steps Signer.image s (rowCost s) (rowCost s) t ∧
      t.pc = loc base 51 ∧ Range s t := by
  have absentDraw : (batch s && long s) = true := h.absent.mpr miss
  obtain ⟨t,path,next,keep⟩ := site.shared.range pc p d
  rw [rowPC,if_pos absentDraw] at next
  exact ⟨by rw [Uniform2752.JoinBounds.width_eq,if_neg (Nat.not_lt.mpr miss)],t,path,next,keep⟩

structure Ready (s t : MachineState) (n : Nat) : Prop extends Kept s t where
  frame : t.getReg .x4 = s.getReg .x4
  step : t.getReg .x13 = s.getReg .x13
  side : t.getReg .x14 = s.getReg .x14
  cursor : t.getReg .x16 = s.getReg .x16
  draw : t.getReg .x20 = current s
  key : t.getReg .x21 = label s (current s)
  space : Span (t.getReg .x16) (32*n)
  stop : (t.getReg .x22).toNat = (t.getReg .x16).toNat + 32*n

theorem prepare (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (h : Fields s nx ny a) (ok : a/2 < Uniform2752.JoinBounds.draws nx ny a)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width nx ny a) :
    ∃ t, Steps Signer.image s (rowCost s+1) (rowCost s+1) t ∧
      t.pc = loc base 39 ∧ Ready s t n := by
  have present : ¬ (batch s && long s) = true := mt h.absent.mp (Nat.not_le.mpr ok)
  obtain ⟨u,path,next,row⟩ := site.shared.range pc p d
  rw [rowPC,if_neg present] at next
  obtain ⟨draw,space,stop⟩ := h.space ok start suffix
  have valid : Span (u.getReg .x20) 32 := by rw [row.drawPtr]; exact draw
  obtain ⟨t,run,here,kept,frame,step,side,cur,ptr,key,last⟩ := site.shared.scan next valid
  refine ⟨t,path.trans run,here,⟨row.toRow.toKept.trans kept,frame.trans row.frame,
    step.trans row.step,side.trans row.side,cur.trans row.cursor,ptr.trans row.drawPtr,?_,?_,?_⟩⟩
  · simp only [key,row.drawPtr,label,word,MachineState.getMem,row.mem]
  · rw [cur,row.cursor]
    exact space
  · rw [last,row.stop,cur,row.cursor]
    exact stop

#print axioms absent
#print axioms prepare
end Alias29.U2752.JoinRange
