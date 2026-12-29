import SignLogHeapSeek2752

/-! See docs/reduction/SignLogHeadSeek2752.md. -/
namespace Alias29.U2752.LogHeap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

open TopSeek
variable {im : Image} {base : Word} {s : MachineState}

theorem Window.join (c : Window im base) (pc : s.pc = loc base 6)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (joinCost s) (joinCost s) t ∧ t.pc = loc base (joinPC s) ∧
      Children s t := by
  let a := out base 6 children.res s
  have run : Steps im s 9 9 a := c.segment children rfl (by decide) (by intro l; cases l <;> rfl) pc (by
    simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
      span.1, span.load 24 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if TopSeek.live s then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases cur : TopSeek.live s = true
  · simp only [joinCost, joinPC, cur, if_true] at ap ⊢
    exact ⟨a, run, ap, keep, by rw [if_pos (by simp [cur])]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [joinCost, joinPC, cur] at ap ⊢
  let b := out base 15 batchTest.res a
  have test : Steps im a 1 1 b := c.segment batchTest rfl (by decide) (by intro l; cases l <;> rfl) ap trivial
  have bp : b.pc = loc base (if batch s then 55 else 16) :=
    branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have preserve : Kept s b := keep.trans (kept rfl rfl)
  by_cases mode : batch s = true
  · simp only [mode, if_true] at bp ⊢
    exact ⟨b, run.trans test, bp, preserve, by rw [if_pos (by simp [mode])]; rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  simp only [mode] at bp ⊢
  have child := c.segment descend rfl (by decide) (by intro l; cases l <;> rfl) bp trivial
  refine ⟨_, (run.trans test).trans child, dest (x := 0xfc0) rfl (by decide),
    preserve.trans (kept rfl rfl), ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg (by simp [cur, mode])]
  rfl

/-- A lazy draw at a fresh join always selects the left child. -/
theorem Window.first_child (c : Window im base) (pc : s.pc = loc base 6)
    {p : Word} {q : BitVec 32} (ptr : s.getReg .x4 = p)
    (mode : s.getReg .x7 = 0) (span : Span p 64) (left : s.getWord32 (p + 16) = q)
    (step : s.getWord32 (p + 24) = 0) (cur : s.getWord32 (p + 28) = 0) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = base ∧ t.getReg .x4 = q.zeroExtend 64 ∧ Kept s t := by
  obtain ⟨t, run, next, pre⟩ := c.join pc (by rw [ptr]; exact span)
  have read (off : Nat) : field s off =
      (s.getWord32 (p + BitVec.ofNat 64 off)).zeroExtend 64 := by
    rw [field, ptr, word_eq_getWord32 span.1]
  have first : field s 16 = q.zeroExtend 64 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) left
  have zero : field s 24 = 0 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) step
  have empty : field s 28 = 0 := by rw [read]; exact congrArg (BitVec.zeroExtend 64) cur
  have inactive : TopSeek.live s = false := by rw [TopSeek.live, empty]; rfl
  have lazy : batch s = false := by rw [batch, mode]; rfl
  have pos := pre.frame
  simp only [joinCost, joinPC, inactive, lazy, Bool.false_eq_true, Bool.false_or, if_false]
    at run next pos
  rw [draw, first, zero, show offset 0 = 0#64 from rfl, BitVec.add_zero] at pos
  rw [loc, Nat.mul_zero, BitVec.add_zero] at next
  exact ⟨t, run, next, pos, pre.toKept⟩

/-- At the first descent, the only relevant fields are the left child,
step and cursor. This applies to either heap base used by the signer. -/
theorem Window.initial_root (c : Window im base) (pc : s.pc = base)
    {p : Word} {q : BitVec 32} (ptr : s.getReg .x4 = p) (ref : s.getReg .x6 = p)
    (mode : s.getReg .x7 = 0) (span : Span p 64) (left : s.getWord32 (p + 16) = q)
    (step : s.getWord32 (p + 24) = 0) (cur : s.getWord32 (p + 28) = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = q.zeroExtend 64 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := c.segment rootTest rfl (by decide) (by intro l; cases l <;> rfl)
    (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have here : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have atRoot : root s = true := by rw [root, ptr, ref, beq_self_eq_true]
  rw [if_pos atRoot] at here
  have frame : a.getReg .x4 = p := ptr
  have keep : Kept s a := kept rfl rfl
  obtain ⟨t,run,next,pos,after⟩ := c.first_child here frame mode span left step cur
  exact ⟨t,start.trans run,next,pos,keep.trans after⟩

end Alias29.U2752.LogHeap.Seek
