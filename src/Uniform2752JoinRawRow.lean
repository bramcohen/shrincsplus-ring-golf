import Uniform2752JoinLoop

/-! Execute a live lower row from actual slot geometry. No hypothesis
about the labels or the values of any hash replies is needed. -/

namespace Alias29.U2752.JoinLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse Uniform2752.JoinCursor Uniform2752.JoinPartner TopSeek
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {s u t : MachineState} {base : Word} {nx ny a k n i cap : Nat}
  {test : Pair → Bool} {outputs : List Pair}

private theorem Updated.before_row {c : Nat} (post : Updated u t a c)
    (keep : Kept s u) (frame : u.getReg .x4 = s.getReg .x4) : Updated s t a c := by
  refine ⟨keep.regs.trans post.regs (fun _ h => h) (fun _ h => h),
    post.frame.trans frame,?_,post.step,post.cur⟩
  intro p hp
  rw [post.keep p (by rwa [stateAddr,frame]),MachineState.getMem,keep.mem]
  rfl


def RawResult (base : Word) (s t : MachineState) (a k n : Nat) :=
  (t.pc = base ∧ Updated s t (a+1) 0) ∨
  ∃ i < n, t.pc = loc base (LowerSeek.matchedIndex base) ∧
    Updated s t a ((startAt s .x8).toNat + 32*(k+i+1)) ∧
    t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s) ∧
    t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i)

theorem run_raw (site : LowerSeek.Site base) (pc : s.pc = loc base 24)
    (frame : Span (s.getReg .x4) 64) (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64)
    (h : JoinRange.Fields s nx ny a) (step : fieldNat s 0 = a) (fit : a+1 < 2^32)
    (start : (s.getReg .x16).toNat = (startAt s .x8).toNat + 32*k)
    (suffix : k+n = width nx ny a)
    (ok : a/2 < Uniform2752.JoinBounds.draws nx ny a) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ rowCost s + 4*n+6 ∧
      RawResult base s t a k n := by
  obtain ⟨u,path,here,ready⟩ := JoinRange.prepare site pc p d h ok start suffix
  have slots (i : Nat) : slot u i = slot s i := by rw [slot,ready.cursor]; rfl
  obtain ⟨t,c,run,cost,exitCase⟩ :=
    site.shared.partners site.matched here (by rw [ready.frame];exact frame) n ready.space ready.stop
  refine ⟨t,_,path.trans run,by omega,?_⟩
  rcases exitCase with ⟨_,next,w⟩ | ⟨i,hi,_,_,next,w,x,y⟩
  · have e := advance_write w (by rw [ready.step]; exact h.index) fit
    exact Or.inl ⟨next,e.before_row ready.toKept ready.frame⟩
  · have st : fieldNat u 0 = a := by
      simpa only [fieldNat,stateAddr,ready.frame,MachineState.getMem,ready.mem] using step
    have lim := ready.space.2
    unfold MEMORY_BYTES at lim
    have e := (saved_write w st (by omega)).before_row ready.toKept ready.frame
    rw [ready.cursor,start,show (startAt s .x8).toNat + 32*k + 32*i + 32 =
      (startAt s .x8).toNat + 32*(k+i+1) by omega] at e
    rw [ready.side,slots,ready.draw] at x y
    exact Or.inr ⟨i,hi,next,e,x,y⟩

#print axioms run_raw
end Alias29.U2752.JoinLoop
