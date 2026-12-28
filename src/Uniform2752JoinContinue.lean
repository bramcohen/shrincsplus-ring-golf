import Uniform2752JoinState
import Uniform2752JoinDraw
import Uniform2752JoinLoop

/-! On entry to a producer, STEP and CUR describe exactly the suspended
prefix. The partner base p is relevant only when CUR is nonzero. -/

namespace Alias29.U2752.JoinContinue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner TopSeek
open Uniform2752.JoinState JoinLoop
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {s t : MachineState} {base : Word} {nx ny a cap p : Nat}
  {test : Pair → Bool} {outputs : List Pair}

def Stored (s : MachineState) (test : Pair → Bool) (nx ny cap p : Nat) (outputs : List Pair) :=
  Frame test nx ny cap (fieldNat s 0) (fieldNat s 1) p outputs

def AtRow (s : MachineState) (test : Pair → Bool) (nx ny cap a : Nat)
    (outputs : List Pair) :=
  ∃ k n, (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k ∧
    k+n = width nx ny a ∧ Inv test nx ny cap (a+1) outputs (pending test a k n)

theorem batch_start (site : LowerSeek.Site base) (pc : s.pc = loc base 55)
    (partner : Span (s.getReg .x8) 64) (drawn : Span (s.getReg .x9) 64)
    (h : JoinRange.Fields s nx ny a) (mode : batch s = true)
    (st : Stored s test nx ny cap p outputs) (step : fieldNat s 0 = a)
    (empty : fieldNat s 1 = 0) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 10 ∧ Row s t ∧
      ((t.pc = loc base (LowerSeek.fullIndex base) ∧ outputs = Uniform2752.JoinReuse.first test nx ny cap) ∨
       (t.pc = loc base 24 ∧ JoinRange.Fields t nx ny a ∧ AtRow t test nx ny cap a outputs)) := by
  unfold Stored at st
  rw [step,empty] at st
  obtain ⟨t,c,path,cost,row,cur,_,cases⟩ := JoinDraw.run site pc partner drawn h mode st.fresh
  refine ⟨t,c,path,cost,row,?_⟩
  rcases cases with ⟨next,_,full⟩ | ⟨next,_,fields,inv⟩
  · exact Or.inl ⟨next,full⟩
  · exact Or.inr ⟨next,fields,0,_,by simp [cur],Nat.zero_add _,inv⟩

/-- A successful child return delivers the draw while the parent has
not yet examined a partner. A blocked request never reaches this PC. -/
theorem lazy_start (site : LowerSeek.Site base) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64)
    (st : Frame test nx ny cap a 0 p outputs)
    (left : (a+2)/2 ≤ nx) (right : (a+1)/2 ≤ ny)
    (index : (word s (field s 20) 24).toNat = a) :
    ∃ t, Steps Signer.image s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧ (t.getReg .x13).toNat = a ∧
      t.getReg .x14 = side (t.getReg .x13) ∧ AtRow t test nx ny cap a outputs := by
  obtain ⟨t,path,next,keep,frame,drawn,partner,step,bit,cur⟩ :=
    site.shared.resume pc child par sibling
  refine ⟨t,path,next,keep,frame,drawn,partner,by rw [step,index],by rw [step,bit],
    0,_,?_,Nat.zero_add _,st.delivered left right⟩
  simp [cur,startAt,partner,TopSeek.first,MachineState.getMem,keep.mem]

theorem live_start (site : LowerSeek.Site base) (pc : s.pc = loc base 6)
    (frame : Span (s.getReg .x4) 64)
    (st : Stored s test nx ny cap (TopSeek.first s (other s)).toNat outputs)
    (savedCursor : fieldNat s 1 ≠ 0) :
    ∃ t, Steps Signer.image s (joinCost s) (joinCost s) t ∧ t.pc = loc base 24 ∧
      Children s t ∧ AtRow t test nx ny cap (fieldNat s 0) outputs := by
  have eq : (field s 28).toNat = fieldNat s 1 := by
    change ((extractWord32 (s.getMem (stateAddr s)) 1).zeroExtend 64).toNat = _
    rw [BitVec.zeroExtend_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  have liveNow : live s = true := by
    apply bne_iff_ne.mpr
    intro e
    exact savedCursor (eq.symm.trans (by rw [e]; rfl))
  obtain ⟨t,path,next,ch⟩ := site.shared.join pc frame
  rw [joinPC,if_pos liveNow] at next
  unfold Stored at st
  obtain ⟨k,n,atCur,len,inv⟩ := st.live savedCursor
  refine ⟨t,path,next,ch,k,n,?_,len,inv⟩
  rw [ch.cursor,eq,atCur,startAt,ch.partner]
  simp only [TopSeek.first,MachineState.getMem,ch.mem]

/-- The caller supplies frame feasibility and the labels from the
child stores. After a match, outputs includes the selected pair. -/
theorem row (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (frame : Span (s.getReg .x4) 64) (partner : Span (s.getReg .x8) 64)
    (drawn : Span (s.getReg .x9) 64) (h : JoinRange.Fields s nx ny a)
    (step : fieldNat s 0 = a) (fit : a+1 < 2^32)
    (st : AtRow s test nx ny cap a outputs) (room : outputs.length < cap)
    (labels : ∀ k n, (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k →
      k+n = width nx ny a → ∀ i < n,
        test (entry a (k+i)) = true ↔ label s (current s) = label s (slot s i)) :
    ∃ t cycles k n, Steps Signer.image s cycles cycles t ∧ cycles ≤ rowCost s + 4*n+6 ∧
      k+n = width nx ny a ∧
      JoinLoop.Result base s t test nx ny cap a k n outputs ∧
      ((t.pc = base ∧ ∀ p, Stored t test nx ny cap p outputs) ∨
       ∃ i < n, t.pc = loc base (LowerSeek.matchedIndex base) ∧
         Stored t test nx ny cap (startAt s .x8).toNat (outputs ++ [entry a (k+i)])) := by
  obtain ⟨k,n,start,len,inv⟩ := st
  obtain ⟨t,c,path,cost,res⟩ := JoinLoop.run site pc frame partner drawn h step fit
    start len (labels k n start len) inv room
  refine ⟨t,c,k,n,path,cost,len,res,?_⟩
  rcases res with ⟨next,w,done⟩ | ⟨i,hi,next,w,_,_,more⟩
  · refine Or.inl ⟨next,fun p => ?_⟩
    unfold Stored
    rw [w.step,w.cur]
    exact advanced done
  · refine Or.inr ⟨i,hi,next,?_⟩
    unfold Stored
    rw [w.step,w.cur]
    exact saved len hi more

#print axioms batch_start
#print axioms lazy_start
#print axioms live_start
#print axioms row
end Alias29.U2752.JoinContinue
