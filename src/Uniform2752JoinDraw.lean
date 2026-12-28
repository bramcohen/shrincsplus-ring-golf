import Uniform2752JoinRange
import Uniform2752JoinLengths

/-! When a batch cursor is empty, the sum of completed A lengths
decides between finishing this producer and starting the next row. -/

namespace Alias29.U2752.JoinDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner TopSeek
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {s t : MachineState} {base : Word} {nx ny a cap : Nat}
  {test : Pair → Bool} {outputs : List Pair}

theorem total_eq (h : JoinRange.Fields s nx ny a) (mode : batch s = true) :
    (total s).toNat = nx + ny := by
  unfold JoinRange.Fields at h
  rw [mode] at h
  exact Uniform2752.JoinLengths.total h

theorem fields (h : JoinRange.Fields s nx ny a) (row : Row s t) :
    JoinRange.Fields t nx ny a := by
  have mode : t.getReg .x7 = s.getReg .x7 := row.regs _ (by decide)
  simpa only [JoinRange.Fields,batch,complete,startAt,TopSeek.first,word,MachineState.getMem,
    row.mem,row.step,row.side,row.other,row.draw,mode] using h

theorem run (site : LowerSeek.Site base) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (h : JoinRange.Fields s nx ny a) (mode : batch s = true)
    (inv : Inv test nx ny cap a outputs []) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 10 ∧ Row s t ∧
      t.getReg .x16 = startAt t .x8 ∧ (t.getReg .x20).toNat = nx+ny ∧
      ((t.pc = loc base (LowerSeek.fullIndex base) ∧ a = nx+ny ∧
          outputs = Uniform2752.JoinReuse.first test nx ny cap) ∨
       (t.pc = loc base 24 ∧ a < nx+ny ∧ JoinRange.Fields t nx ny a ∧
          Inv test nx ny cap (a+1) outputs (pending test a 0 (width nx ny a)))) := by
  obtain ⟨t,path,next,row,cur,length⟩ := site.batch_draw pc p d
  have len := total_eq h mode
  have atStart : t.getReg .x16 = startAt t .x8 := by
    simp only [cur,startAt,TopSeek.first,row.other,MachineState.getMem,row.mem]
  have eq : done s = true ↔ nx+ny ≤ a := by
    simp [done,BitVec.ult,len,h.index]
  refine ⟨t,_,path,by split <;> decide,row,atStart,by rw [length,len],?_⟩
  by_cases stop : done s = true
  · rw [if_pos stop] at next
    have last := Nat.le_antisymm inv.limit (eq.mp stop)
    exact Or.inl ⟨next,last,Uniform2752.JoinCursor.finish inv (Or.inr ⟨last,rfl⟩)⟩
  · rw [if_neg stop] at next
    have more := Nat.lt_of_not_le (mt eq.mpr stop)
    exact Or.inr ⟨next,more,fields h row,begin_row inv more⟩

#print axioms run
end Alias29.U2752.JoinDraw
