import SignOwnerPair
import TopHashCode

/-! At the second menu return the parent is at step one. The right
label is the draw and the whole partner range consists of the single
record delivered by the first call. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek
variable {h : Height} {s t u : MachineState}

def Height.leftRecord (h : Height) := atByte h.firstList
def Height.rightRecord (h : Height) := atByte h.secondList

theorem Height.leftRecordSpan (h : Height) : Span h.leftRecord 32 := by
  cases h <;> unfold Span <;> decide

theorem Height.rightRecordSpan (h : Height) : Span h.rightRecord 32 := by
  cases h <;> unfold Span <;> decide

structure LoadedPair (h : Height) (s t : MachineState) : Prop extends Kept s t where
  pc : t.pc = loc h.seek 39
  parent : t.getReg .x4 = h.parentPtr
  step : t.getReg .x13 = 1
  bit : t.getReg .x14 = 1
  cursor : t.getReg .x16 = h.leftRecord
  draw : t.getReg .x20 = h.rightRecord
  key : t.getReg .x21 = label s h.rightRecord
  stop : t.getReg .x22 = h.leftRecord + 32

private theorem readFirst {f x : Nat} (align : (atByte f).toNat % 8 = 0)
    (small : x < 2^64) (row : OwnerTip.read t f = x) : TopSeek.first t (atByte f) = atByte x := by
  apply BitVec.eq_of_toNat_eq
  rw [first_eq,word_read align,Nat.add_zero,row,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem RightReturn.load (r : RightReturn h s t) :
    ∃ u, Steps image t 16 16 u ∧ LoadedPair h t u := by
  have code := h.site.shared
  have p : field t 20 = h.parentPtr := by rw [field,r.node]; exact r.parent
  have sib : t.getReg .x4 ^^^ 64 = atByte h.firstFrame := by rw [r.node]; cases h <;> rfl
  obtain ⟨a,up,here,k,par,rgt,lft,step,bit,beginAt⟩ := code.resume r.pc
    (by rw [r.node]; exact h.rightSpan) (by rw [p]; exact h.parentSpan)
    (by rw [sib]; exact h.leftSpan)
  have z : word t h.parentPtr 24 = 1 := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,r.step]; rfl
  rw [p] at par
  rw [r.node] at rgt
  rw [sib] at lft beginAt
  rw [p,z] at step bit
  have left : TopSeek.first t (atByte h.firstFrame) = h.leftRecord :=
    readFirst h.leftSpan.1 (by cases h <;> decide) r.first
  have right : TopSeek.first t h.secondPtr = h.rightRecord :=
    readFirst h.rightSpan.1 (by cases h <;> decide) r.second
  rw [left] at beginAt
  obtain ⟨b,test,scan,row⟩ := code.range here (by rw [lft]; exact h.leftSpan)
    (by rw [rgt]; exact h.rightSpan)
  have lazy : batch a = false := by rw [batch,k.regs _ (by decide),r.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at scan
  have off : displacement a = 0#64 := by rw [displacement,step]; rfl
  have atDraw : b.getReg .x20 = h.rightRecord := by
    rw [row.drawPtr,current,off,BitVec.add_zero,startAt,rgt,TopSeek.first,MachineState.getMem,k.mem]
    exact right
  have stop : b.getReg .x22 = h.leftRecord + 32 := by
    rw [row.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),limit,off,
      BitVec.add_zero,bit,startAt,lft,TopSeek.first,MachineState.getMem,k.mem]
    exact congrArg (· + 32) left
  obtain ⟨c,load,here',next,node,idx,side,cur,draw,key,lim⟩ := code.scan scan
    (by rw [atDraw]; exact h.rightRecordSpan)
  have before := k.trans row.toKept
  rw [atDraw,label,word,MachineState.getMem,before.mem] at key
  exact ⟨_,(up.trans test).trans load,before.trans next,here',node.trans (row.frame.trans par),
    idx.trans (row.step.trans step),side.trans (row.side.trans bit),
    cur.trans (row.cursor.trans beginAt),draw.trans atDraw,key,lim.trans stop⟩

structure Compared (h : Height) (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  parent : t.getReg .x4 = h.parentPtr
  mem : ∀ x, x ≠ h.parentPtr+24 → t.getMem x = s.getMem x
  branch :
    (label s h.leftRecord = label s h.rightRecord ∧ t.pc = loc h.seek 90 ∧
      t.getReg .x17 = h.leftRecord ∧ t.getReg .x18 = h.rightRecord ∧
      t.getMem (h.parentPtr+24) = replaceWord32 1 1 ((h.leftRecord+32).truncate 32)) ∨
    (label s h.leftRecord ≠ label s h.rightRecord ∧ t.pc = h.seek ∧ t.getMem (h.parentPtr+24) = 2)

theorem RightReturn.compare (r : RightReturn h s t) :
    ∃ u, Steps image t 25 25 u ∧ Compared h t u := by
  obtain ⟨v,pre,a⟩ := r.load
  have z : slot v 0 = h.leftRecord := by
    rw [slot,a.cursor,show BitVec.ofNat 64 (32*0) = 0#64 from rfl,BitVec.add_zero]
  have valid : Span (v.getReg .x4) 64 := by rw [a.parent]; exact h.parentSpan
  have present : Present v 0 := by
    rw [Present,z,a.stop]
    exact ⟨by cases h <;> rfl,h.leftRecordSpan⟩
  have target : label v (slot v 0) = label t h.leftRecord := by
    rw [z,label,word,MachineState.getMem,a.mem]; rfl
  have addr : stateAddr v = h.parentPtr+24 := by rw [stateAddr,a.parent]
  have old : v.getMem (h.parentPtr+24) = 1 := (congrFun a.mem _).trans r.step
  by_cases eq : label t h.leftRecord = label t h.rightRecord
  · obtain ⟨u,hit,pc,write,left,right⟩ := h.site.shared.found h.site.matched a.pc valid
      (by intro i hi; omega) present (by rw [target,a.key,eq])
    rw [z,addr,old] at write
    have stored := write.stored
    rw [addr] at stored
    rw [a.bit,if_pos (by decide),z] at left
    rw [a.bit,if_pos (by decide),a.draw] at right
    exact ⟨_,pre.trans hit,a.regs.trans write.regs (fun _ h => h) (fun _ h => h),
      write.frame.trans a.parent,
      fun x hx => (write.keep x (by rw [addr]; exact hx)).trans (congrFun a.mem x),
      .inl ⟨eq,pc,left,right,stored⟩⟩
  · have skip : Skipped v 1 := by
      intro i hi
      rw [show i = 0 by omega]
      exact ⟨present,by rw [a.key,target]; exact Ne.symm eq⟩
    obtain ⟨u,miss,pc,write,_⟩ := h.site.shared.exhausted_range a.pc valid skip
      (by rw [slot,a.cursor,a.stop]; cases h <;> rfl)
    rw [incWord,addr,a.step,old] at write
    have stored := write.stored
    rw [addr] at stored
    exact ⟨_,pre.trans miss,a.regs.trans write.regs (fun _ h => h) (fun _ h => h),
      write.frame.trans a.parent,
      fun x hx => (write.keep x (by rw [addr]; exact hx)).trans (congrFun a.mem x),
      .inr ⟨eq,pc,stored⟩⟩

theorem Compared.ready (c : Compared h t u) (r : RightReturn h s t) (ports : Cached.Ports t)
    (same : label t h.leftRecord = label t h.rightRecord) : TopHash.PairReady u := by
  rcases c.branch with ⟨_,_,left,right,_⟩|⟨ne,_⟩
  · refine ⟨⟨(c.regs _ (by decide)).trans ports.mode,(c.regs _ (by decide)).trans ports.src,
      (c.regs _ (by decide)).trans ports.len,(c.regs _ (by decide)).trans ports.dst,
      (c.regs _ (by decide)).trans r.radix⟩,?_,?_,?_,?_⟩
    · rw [c.parent,c.regs _ (by decide),r.root]; cases h <;> decide
    · rw [c.parent]; cases h <;> constructor <;> decide
    · rw [left]; cases h <;> constructor <;> decide
    · rw [right]; cases h <;> constructor <;> decide
  · exact False.elim (ne same)

theorem Compared.outside (a : Compared h s t) (x : Word)
    (away : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  apply a.mem
  intro eq
  rw [eq] at away
  cases h <;> revert away <;> decide

end Alias29.U2752.Signer.Scan.Stores.Owner
