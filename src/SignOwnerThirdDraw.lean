import SignMenuRouteThird

/-! The parent resumes after the third menu at step zero or step two.
Both cases have even step, so the appended record is the left draw.
The first pass compares it with exactly as many records as were in
the drawing child's list before the menu. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
open Owner (Height Target)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {h : Height} {s t u : MachineState} {x : Word} {k f z len o : Nat}
open WordMem

def thirdRecord (h : Height) := atByte h.firstList + 32
def peerStart (s : MachineState) (f : Nat) := TopSeek.first s (atByte f ^^^ 64)
def thirdSteps (o : Nat) := if o = 0 then 25 else 21

structure ThirdLoaded (h : Height) (f z len o : Nat) (s t : MachineState) : Prop
    extends Kept s t where
  pc : t.pc = loc h.seek 39
  parent : t.getReg .x4 = thirdParent h o
  step : t.getReg .x13 = if o = 0 then 2 else 0
  bit : t.getReg .x14 = 0
  cursor : t.getReg .x16 = peerStart s f
  draw : t.getReg .x20 = atByte z + BitVec.ofNat 64 (32*len)
  key : t.getReg .x21 = label s (atByte z + BitVec.ofNat 64 (32*len))
  stop : t.getReg .x22 = peerStart s f + BitVec.ofNat 64 (32*len)

theorem ThirdReturn.load (r : ThirdReturn h f z len o t) (target : Target h x k f z len o) :
    ∃ u, Steps image t 16 16 u ∧ ThirdLoaded h f z len o t u := by
  have child : Span (atByte f) 64 := by cases target <;> cases h <;> unfold Span <;> decide
  have parent : Span (thirdParent h o) 64 := by
    cases target <;> cases h <;> unfold Span thirdParent <;> decide
  have sibling : Span (atByte f ^^^ 64) 64 := by
    cases target <;> cases h <;> unfold Span <;> decide
  have recSpan : Span (atByte z + BitVec.ofNat 64 (32*len)) 32 := by
    cases target <;> cases h <;> unfold Span <;> decide
  have code := h.site.shared
  have p : field t 20 = thirdParent h o := by rw [field,r.ptr,r.parent]
  obtain ⟨a,up,here,keep,par,draw,sib,step,bit,beginAt⟩ := code.resume r.pc
    (by rw [r.ptr]; exact child) (by rw [p]; exact parent) (by rw [r.ptr]; exact sibling)
  have idx : TopSeek.word t (thirdParent h o) 24 = if o = 0 then 2 else 0 := by
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,r.step]
    split <;> rfl
  rw [p,idx] at step bit
  rw [p] at par
  rw [r.ptr] at draw sib beginAt
  have side0 : a.getReg .x14 = 0 := by rw [bit]; split <;> rfl
  have start : TopSeek.first t (atByte f) = atByte z := by
    apply BitVec.eq_of_toNat_eq
    rw [first_eq,Owner.word_read child.1,Nat.add_zero,r.start,atByte,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by cases target <;> cases h <;> decide)]
  obtain ⟨b,test,scan,row⟩ := code.range here (by rw [sib]; exact sibling)
    (by rw [draw]; exact child)
  have lazy : batch a = false := by rw [batch,keep.regs _ (by decide),r.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at scan
  have off : displacement a = BitVec.ofNat 64 (32*len) := by
    rw [displacement,step]; cases target <;> rfl
  have atDraw : b.getReg .x20 = atByte z + BitVec.ofNat 64 (32*len) := by
    rw [row.drawPtr,current,off,startAt,draw,TopSeek.first,MachineState.getMem,keep.mem]
    exact congrArg (· + _) start
  have stop : b.getReg .x22 = peerStart t f + BitVec.ofNat 64 (32*len) := by
    rw [row.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),limit,off,side0,
      show ((0:Word) <<< (5:Nat)) = 0#64 from rfl,BitVec.add_zero,startAt,sib,TopSeek.first,
      MachineState.getMem,keep.mem]
    rfl
  obtain ⟨c,load,here',next,node,index,side,cur,ptr,key,lim⟩ := code.scan scan
    (by rw [atDraw]; exact recSpan)
  have before := keep.trans row.toKept
  rw [atDraw,label,TopSeek.word,MachineState.getMem,before.mem] at key
  exact ⟨_,(up.trans test).trans load,before.trans next,here',node.trans (row.frame.trans par),
    index.trans (row.step.trans step),side.trans (row.side.trans side0),
    cur.trans (row.cursor.trans beginAt),ptr.trans atDraw,key,lim.trans stop⟩

structure ThirdDecision (h : Height) (o : Nat) (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  parent : t.getReg .x4 = thirdParent h o
  mem : ∀ x, x ≠ thirdParent h o+24 → t.getMem x = s.getMem x
  branch :
    (o = 2 ∧ t.pc = h.seek ∧ t.getMem (h.parentPtr+64+24) = 1) ∨
    (o = 0 ∧ label s (thirdRecord h) ≠ label s h.rightRecord ∧ t.pc = h.seek ∧
      t.getMem (h.parentPtr+24) = 3) ∨
    (o = 0 ∧ label s (thirdRecord h) = label s h.rightRecord ∧ t.pc = loc h.seek 90 ∧
      t.getReg .x17 = thirdRecord h ∧ t.getReg .x18 = h.rightRecord ∧
      t.getMem (h.parentPtr+24) = replaceWord32 2 1 ((h.rightRecord+32).truncate 32))

theorem ThirdReturn.dispatch (r : ThirdReturn h f z len o s) (target : Target h x k f z len o)
    (right : o = 0 → TopSeek.first s h.secondPtr = h.rightRecord) :
    ∃ t, Steps image s (thirdSteps o) (thirdSteps o) t ∧ ThirdDecision h o s t := by
  obtain ⟨v,pre,a⟩ := r.load target
  have valid : Span (v.getReg .x4) 64 := by
    rw [a.parent]; cases target <;> cases h <;> unfold Span thirdParent <;> decide
  have addr : stateAddr v = thirdParent h o+24 := by rw [stateAddr,a.parent]
  have old : v.getMem (thirdParent h o+24) = if o = 0 then 2 else 0 := (congrFun a.mem _).trans r.step
  cases target with
  | third =>
    obtain ⟨u,miss,pc,write,_⟩ := h.site.shared.exhausted_range (n := 0) a.pc valid
      (by intro i hi; omega) (by rw [slot,a.cursor,a.stop]; simp [BitVec.ult])
    rw [incWord,addr,a.step,old] at write
    have stored := write.stored
    rw [addr] at stored
    exact ⟨_,pre.trans miss,a.regs.trans write.regs (fun _ h => h) (fun _ h => h),
      write.frame.trans a.parent,
      fun x hx => (write.keep x (by rw [addr]; exact hx)).trans (congrFun a.mem x),
      .inl ⟨rfl,pc,stored⟩⟩
  | again =>
    have peer : peerStart s h.firstFrame = h.rightRecord := by
      unfold peerStart
      rw [show atByte h.firstFrame ^^^ 64 = h.secondPtr by cases h <;> rfl]
      exact right rfl
    have start : slot v 0 = h.rightRecord := by
      rw [slot,a.cursor,peer,show BitVec.ofNat 64 (32*0) = 0#64 from rfl,BitVec.add_zero]
    have present : Present v 0 := by
      rw [Present,start,a.stop,peer]
      exact ⟨by cases h <;> rfl,h.rightRecordSpan⟩
    have other : label v (slot v 0) = label s h.rightRecord := by
      rw [start,label,TopSeek.word,MachineState.getMem,a.mem]; rfl
    have key : v.getReg .x21 = label s (thirdRecord h) := a.key
    by_cases eq : label s (thirdRecord h) = label s h.rightRecord
    · obtain ⟨u,hit,pc,write,left,right⟩ := h.site.shared.found h.site.matched a.pc valid
        (by intro i hi; omega) present (by rw [other,key,eq])
      rw [start,addr,old] at write
      have stored := write.stored
      rw [addr] at stored
      rw [a.bit,if_neg (by decide),a.draw] at left
      rw [a.bit,if_neg (by decide),start] at right
      exact ⟨_,pre.trans hit,a.regs.trans write.regs (fun _ h => h) (fun _ h => h),
        write.frame.trans a.parent,
        fun x hx => (write.keep x (by rw [addr]; exact hx)).trans (congrFun a.mem x),
        .inr (.inr ⟨rfl,eq,pc,left,right,stored⟩)⟩
    · have skip : Skipped v 1 := by
        intro i hi
        rw [show i = 0 by omega]
        exact ⟨present,by rw [key,other]; exact eq⟩
      obtain ⟨u,miss,pc,write,_⟩ := h.site.shared.exhausted_range a.pc valid skip
        (by rw [slot,a.cursor,peer,a.stop,peer]; cases h <;> rfl)
      rw [incWord,addr,a.step,old] at write
      have stored := write.stored
      rw [addr] at stored
      exact ⟨_,pre.trans miss,a.regs.trans write.regs (fun _ h => h) (fun _ h => h),
        write.frame.trans a.parent,
        fun x hx => (write.keep x (by rw [addr]; exact hx)).trans (congrFun a.mem x),
        .inr (.inl ⟨rfl,eq,pc,stored⟩)⟩

theorem ThirdDecision.outside (a : ThirdDecision h o s t) (x : Word)
    (away : x.toNat < 0x101000 ∨ 0x103000 ≤ x.toNat) : t.getMem x = s.getMem x := by
  apply a.mem
  intro eq
  rw [eq,thirdParent] at away
  split at away <;> cases h <;> revert away <;> decide

theorem ThirdDecision.ready (c : ThirdDecision h o s t) (r : ThirdReturn h f z len o s)
    (ports : Cached.Ports s) (again : o = 0)
    (same : label s (thirdRecord h) = label s h.rightRecord) : TopHash.PairReady t := by
  rcases c.branch with ⟨other,_⟩|⟨_,ne,_⟩|⟨_,_,_,left,right,_⟩
  · omega
  · exact False.elim (ne same)
  · refine ⟨⟨(c.regs _ (by decide)).trans ports.mode,(c.regs _ (by decide)).trans ports.src,
      (c.regs _ (by decide)).trans ports.len,(c.regs _ (by decide)).trans ports.dst,
      (c.regs _ (by decide)).trans r.radix⟩,?_,?_,?_,?_⟩
    · rw [c.parent,thirdParent,if_pos again,c.regs _ (by decide),r.root]; cases h <;> decide
    · rw [c.parent,thirdParent,if_pos again]; cases h <;> constructor <;> decide
    · rw [left]; cases h <;> constructor <;> decide
    · rw [right]; cases h <;> constructor <;> decide

end Alias29.U2752.Signer.Scan.Attached.Route
