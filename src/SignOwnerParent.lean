import SignOwnerNeighbors

/-! The first menu appended the draw on the left. At step zero the
other list still contributes no candidates. The scan reads only
the draw's label, advances the parent step, and clears its cursor. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek
variable {h : Height} {s t u : MachineState} {q : Hash}

theorem word_read {f : Nat} (a : (atByte f).toNat % 8 = 0) (s : MachineState) (k : Nat) :
    (word s (atByte f) k).toNat = OwnerTip.read s (f+k) := by
  rw [word_eq_getWord32 a,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),
    OwnerTip.read,OwnerTip.w,BitVec.ofNat_add]
  rfl

structure Increment (h : Height) (s t : MachineState) : Prop where
  regs : RegsPreserved scratch s t
  stored : t.getMem (h.parentPtr+24) = 1
  mem : ∀ x, x ≠ h.parentPtr+24 → t.getMem x = s.getMem x

theorem Increment.thenKeep (a : Increment h s t) (b : Kept t u) : Increment h s u :=
  ⟨a.regs.trans b.regs (fun _ h => h) (fun _ h => h),
    (congrFun b.mem _).trans a.stored,fun x hx => (congrFun b.mem x).trans (a.mem x hx)⟩

theorem Height.leftSpan (h : Height) : Span (atByte h.firstFrame) 64 := by
  cases h <;> unfold Span <;> decide

theorem Height.rightSpan (h : Height) : Span h.secondPtr 64 := by
  cases h <;> unfold Span <;> decide

theorem Height.parentSpan (h : Height) : Span h.parentPtr 64 := by
  cases h <;> unfold Span <;> decide

theorem Resumed.parent (r : Resumed h q s t) (f : FreshPair h t) :
    ∃ u, Steps image t 21 21 u ∧ u.pc = h.seek ∧
      u.getReg .x4 = h.parentPtr ∧ Increment h t u := by
  have code := h.site.shared
  have p : field t 20 = h.parentPtr := by rw [field,r.node]; exact f.leftParent
  have sib : t.getReg .x4 ^^^ 64 = h.secondPtr := by rw [r.node]; cases h <;> rfl
  obtain ⟨a,up,here,k,par,lft,rgt,step,bit,beginAt⟩ := code.resume r.pc
    (by rw [r.node]; exact h.leftSpan) (by rw [p]; exact h.parentSpan)
    (by rw [sib]; exact h.rightSpan)
  have z : word t h.parentPtr 24 = 0 := by
    rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,f.step]; rfl
  rw [p] at par
  rw [r.node] at lft
  rw [sib] at rgt beginAt
  rw [p,z] at step bit
  rw [first_eq,f.start] at beginAt
  have draw : first t (atByte h.firstFrame) = atByte h.firstList := by
    apply BitVec.eq_of_toNat_eq
    rw [first_eq,word_read h.leftSpan.1,Nat.add_zero,r.start]
    cases h <;> rfl
  obtain ⟨b,test,scan,row⟩ := code.range here (by rw [rgt]; exact h.rightSpan)
    (by rw [lft]; exact h.leftSpan)
  have lazy : batch a = false := by rw [batch,k.regs _ (by decide),r.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at scan
  have off : displacement a = 0#64 := by rw [displacement,step]; rfl
  have atDraw : b.getReg .x20 = atByte h.firstList := by
    rw [row.drawPtr,current,off,BitVec.add_zero,startAt,lft,first,MachineState.getMem,k.mem]
    exact draw
  have stop : b.getReg .x22 = atByte h.secondList := by
    rw [row.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),limit,off,
      BitVec.add_zero,bit,show (side 0 <<< (5 : Nat)) = 0#64 from rfl,BitVec.add_zero,startAt,rgt,
      first_eq,word,MachineState.getMem,k.mem]
    exact f.start
  obtain ⟨c,load,here',next,node,idx,_,cur,_,_,lim⟩ := code.scan scan
    (by rw [atDraw]; cases h <;> unfold Span <;> decide)
  rw [row.frame,par] at node
  rw [row.step,step] at idx
  rw [row.cursor,beginAt] at cur
  rw [stop] at lim
  obtain ⟨u,inc,back,write,_⟩ := code.exhausted_range (n := 0) here'
    (by rw [node]; exact h.parentSpan) (by intro i hi; omega)
    (by rw [slot,cur,lim]; cases h <;> rfl)
  have keep := (k.trans row.toKept).trans next
  have addr : stateAddr c = h.parentPtr+24 := by rw [stateAddr,node]
  have store := write.stored
  have old : c.getMem (h.parentPtr+24) = 0 := (congrFun keep.mem _).trans f.step
  rw [incWord,addr,idx,old] at store
  exact ⟨_,((up.trans test).trans load).trans inc,back,write.frame.trans node,
    keep.regs.trans write.regs (fun _ h => h) (fun _ h => h),store,
    fun x ne => (write.keep x (by rw [addr]; exact ne)).trans (congrFun keep.mem x)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner
