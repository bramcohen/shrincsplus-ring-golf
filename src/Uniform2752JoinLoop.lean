import Uniform2752JoinRange
import Uniform2752JoinMachine
import WordMem

/-! One lower-tree row from have through the frame update. A missing
batch draw advances directly. On a hit the pair is selected for the
next insertion or callback, with the updated cursor in memory. -/

namespace Alias29.U2752.JoinLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner TopSeek
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

def fieldNat (s : MachineState) (i : Nat) :=
  (extractWord32 (s.getMem (stateAddr s)) i).toNat

structure Updated (s t : MachineState) (a cursor : Nat) : Prop where
  regs : RegsPreserved scratch s t
  frame : t.getReg .x4 = s.getReg .x4
  keep : ∀ p, p ≠ stateAddr s → t.getMem p = s.getMem p
  step : fieldNat t 0 = a
  cur : fieldNat t 1 = cursor

variable {s u t : MachineState} {base : Word} {nx ny a k n i cap : Nat}
  {test : Pair → Bool} {outputs : List Pair}

private theorem Updated.pre {c : Nat} (post : Updated u t a c)
    (keep : Kept s u) (frame : u.getReg .x4 = s.getReg .x4) : Updated s t a c := by
  refine ⟨keep.regs.trans post.regs (fun _ h => h) (fun _ h => h),
    post.frame.trans frame,?_,post.step,post.cur⟩
  intro p hp
  rw [post.keep p (by rwa [stateAddr,frame]),MachineState.getMem,keep.mem]
  rfl

theorem advance_write (w : Write u t (incWord u)) (index : (u.getReg .x13).toNat = a)
    (fit : a+1 < 2^32) : Updated u t (a+1) 0 := by
  have addr : stateAddr t = stateAddr u := by rw [stateAddr,w.frame]; rfl
  refine ⟨w.regs,w.frame,w.keep,?_,?_⟩
  · rw [fieldNat,addr,w.stored,incWord,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1,BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth,BitVec.toNat_add,index,show (1 : Word).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : a+1 < 2^64),Nat.mod_eq_of_lt fit]
  · rw [fieldNat,addr,w.stored,incWord,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl

theorem saved_write (w : Write u t (replaceWord32 (u.getMem (stateAddr u)) 1
    ((slot u i + 32).truncate 32))) (step : fieldNat u 0 = a)
    (fit : (u.getReg .x16).toNat + 32*i + 32 ≤ 2^24) :
    Updated u t a ((u.getReg .x16).toNat + 32*i + 32) := by
  have addr : stateAddr t = stateAddr u := by rw [stateAddr,w.frame]; rfl
  refine ⟨w.regs,w.frame,w.keep,?_,?_⟩
  · rw [fieldNat,addr,w.stored,(WordMem.extractWord32_replaceWord32_other _ _).2]
    exact step
  · rw [fieldNat,addr,w.stored,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,
      slot,BitVec.toNat_add,BitVec.toNat_ofNat,show (32 : Word).toNat = 32 by rfl]
    omega

def Result (base : Word) (s t : MachineState) (test : Pair → Bool)
    (nx ny cap a k n : Nat) (outputs : List Pair) : Prop :=
  (t.pc = base ∧ Updated s t (a+1) 0 ∧ Inv test nx ny cap (a+1) outputs []) ∨
  ∃ i < n, t.pc = loc base (LowerSeek.matchedIndex base) ∧
    Updated s t a ((startAt s .x8).toNat + 32*(k+i+1)) ∧
    t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s) ∧
    t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i) ∧
    Inv test nx ny cap (a+1) (outputs ++ [entry a (k+i)])
      (pending test a (k+i+1) (n-(i+1)))

theorem run (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (frame : Span (s.getReg .x4) 64) (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (h : JoinRange.Fields s nx ny a) (step : fieldNat s 0 = a) (fit : a+1 < 2^32)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width nx ny a)
    (labels : ∀ i < n, test (entry a (k+i)) = true ↔ label s (current s) = label s (slot s i))
    (inv : Inv test nx ny cap (a+1) outputs (pending test a k n))
    (room : outputs.length < cap) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ rowCost s + 4*n+6 ∧
      Result base s t test nx ny cap a k n outputs := by
  by_cases ok : a/2 < Uniform2752.JoinBounds.draws nx ny a
  · obtain ⟨u,path,here,ready⟩ := JoinRange.prepare site pc p d h ok start suffix
    have slots (i : Nat) : slot u i = slot s i := by rw [slot,ready.cursor]; rfl
    have same (i : Nat) (hi : i < n) :
        test (entry a (k+i)) = true ↔ u.getReg .x21 = label u (slot u i) := by
      simp only [ready.key,slots,label,word,MachineState.getMem,ready.mem]
      exact labels i hi
    obtain ⟨t,c,run,cost,exitCase⟩ := JoinMachine.scan_suffix (JoinMachine.lower site) here
      (by rw [ready.frame]; exact frame) ready.space ready.stop same inv room
    refine ⟨t,_,path.trans run,by omega,?_⟩
    rcases exitCase with ⟨next,w,done⟩ | ⟨i,hi,next,w,x,y,more⟩
    · have e := advance_write w (by rw [ready.step]; exact h.index) fit
      exact Or.inl ⟨next,e.pre ready.toKept ready.frame,done⟩
    · have st : fieldNat u 0 = a := by
        simpa only [fieldNat,stateAddr,ready.frame,MachineState.getMem,ready.mem] using step
      have lim := ready.space.2
      unfold MEMORY_BYTES at lim
      have e := (saved_write w st (by omega)).pre ready.toKept ready.frame
      rw [ready.cursor,start,show (startAt s .x8).toNat + 32*k + 32*i + 32 =
        (startAt s .x8).toNat + 32*(k+i+1) by omega] at e
      rw [ready.side,slots,ready.draw] at x y
      exact Or.inr ⟨i,hi,next,e,x,y,more⟩
  · obtain ⟨zero,u,path,here,row⟩ := JoinRange.absent site pc p d h (Nat.le_of_not_lt ok)
    obtain ⟨t,run,next,w,_⟩ := site.shared.advance here (by rw [row.frame]; exact frame)
    have e := advance_write w (by rw [row.step]; exact h.index) fit
    have done : Inv test nx ny cap (a+1) outputs [] := by
      rw [show n = 0 by omega] at inv
      exact inv
    exact ⟨t,_,path.trans run,by omega,Or.inl ⟨next,e.pre row.toRow.toKept row.frame,done⟩⟩

#print axioms run
end Alias29.U2752.JoinLoop
