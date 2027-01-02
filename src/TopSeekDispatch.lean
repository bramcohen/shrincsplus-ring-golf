import TopSeekCode

/-! HT3's ordered seek tests and half-step dispatch. The root goes
directly to join. Other frames check room before testing for a tip. -/

namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

variable {im : Image} {base : Word} {i j k : Nat} {r : Result} {s t : MachineState}

theorem branch {test : Bool} (x y : Word) (pc : r.pc.eval s = if test then x else y)
    (yes : BitVec.ofNat 64 (4*i) + (x - 0x1000#64) = BitVec.ofNat 64 (4*j))
    (no : BitVec.ofNat 64 (4*i) + (y - 0x1000#64) = BitVec.ofNat 64 (4*k)) :
    (out base i r s).pc = loc base (if test then j else k) := by
  split
  · rename_i h
    exact dest (pc.trans (if_pos h)) yes
  · rename_i h
    exact dest (pc.trans (if_neg h)) no

def field (s : MachineState) (off : Nat) := word s (s.getReg .x4) off

def root (s : MachineState) := s.getReg .x4 == s.getReg .x6
def full (s : MachineState) := !(field s 4).ult (field s 8)
def tip (s : MachineState) := field s 16 == 0

def seekPC (s : MachineState) :=
  if root s then 6 else if full s then 159 else if tip s then 65 else 6

def seekCost (s : MachineState) :=
  if root s then 1 else if full s then 4 else 6

/-- The cost includes the branch to join, full, or tip. No load at all
is required on the root path. -/
theorem seek (c : CodeAt im base code) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (seekCost s) (seekCost s) t ∧ t.pc = loc base (seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have first : Steps im s 1 1 a :=
    segment c rootTest rfl (by decide) (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  by_cases hr : root s = true
  · rw [seekCost, seekPC, if_pos hr, if_pos hr]
    rw [if_pos hr] at ap
    exact ⟨a, first, ap, rfl, kept rfl rfl⟩
  rw [if_neg hr] at ap
  rw [seekCost, seekPC, if_neg hr, if_neg hr]
  let b := out base 1 roomTest.res a
  have second : Steps im a 3 3 b := segment c roomTest rfl (by decide) ap (by
    simp only [Result.obligs, roomTest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 8 (by decide) (by decide), span.1, span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 159 else 4) :=
    branch 0x1278 0x100c (by
      simp only [roomTest.res, E.eval, CmpOp.eval, UnOp.eval, LoadKind.fromWord,
        full, field, word, show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl, BitVec.add_zero]
      rfl) (by decide) (by decide)
  have keepB : Kept s b := (show Kept s a from kept rfl rfl).trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf, if_pos hf]
    rw [if_pos hf] at bp
    exact ⟨b, first.trans second, bp, rfl, keepB⟩
  rw [if_neg hf] at bp
  rw [if_neg hf, if_neg hf]
  have third := segment c tipTest rfl (by decide) bp (by
    simp only [Result.obligs, tipTest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.1, span.load 16 (by decide) (by decide)⟩)
  exact ⟨_, (first.trans second).trans third, branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl, keepB.trans (kept rfl rfl)⟩

def side (step : Word) := step &&& 1
def offset (step : Word) := side step <<< (6 : Nat)
def draw (s : MachineState) := field s 16 + offset (field s 24)
def other (s : MachineState) := field s 16 + (offset (field s 24) ^^^ 64)
def live (s : MachineState) := field s 28 != 0
def batch (s : MachineState) := s.getReg .x7 != 0

def joinPC (s : MachineState) := if live s then 24 else if batch s then 55 else 0
def joinCost (s : MachineState) := if live s then 9 else if batch s then 10 else 12

structure Children (s t : MachineState) : Prop extends Kept s t where
  frame : t.getReg .x4 = (if live s || batch s then s.getReg .x4 else draw s)
  drawn : t.getReg .x9 = draw s
  partner : t.getReg .x8 = other s
  step : t.getReg .x13 = field s 24
  bit : t.getReg .x14 = side (field s 24)
  cursor : t.getReg .x16 = field s 28

/-- A saved cursor resumes before either mode test. A fresh lazy
draw descends to its child. A fresh batch draw goes to the length test. -/
theorem Shared.join (c : Shared im base) (pc : s.pc = loc base 6)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (joinCost s) (joinCost s) t ∧ t.pc = loc base (joinPC s) ∧
      Children s t := by
  let a := out base 6 children.res s
  have run : Steps im s 9 9 a := c.segment children rfl (by decide) rfl pc (by
    simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
      span.1, span.load 24 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if live s then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases cur : live s = true
  · simp only [joinCost, joinPC, cur, if_true] at ap ⊢
    exact ⟨a, run, ap, keep, by rw [if_pos (by simp [cur])]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [joinCost, joinPC, cur] at ap ⊢
  let b := out base 15 batchTest.res a
  have test : Steps im a 1 1 b := c.segment batchTest rfl (by decide) rfl ap trivial
  have bp : b.pc = loc base (if batch s then 55 else 16) :=
    branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have preserve : Kept s b := keep.trans (kept rfl rfl)
  by_cases mode : batch s = true
  · simp only [mode, if_true] at bp ⊢
    exact ⟨b, run.trans test, bp, preserve, by rw [if_pos (by simp [mode])]; rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  simp only [mode] at bp ⊢
  have child := c.segment descend rfl (by decide) rfl bp trivial
  refine ⟨_, (run.trans test).trans child, dest (x := 0xfc0) rfl (by decide),
    preserve.trans (kept rfl rfl), ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg (by simp [cur, mode])]
  rfl

theorem join (c : CodeAt im base code) (pc : s.pc = loc base 6)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps im s (joinCost s) (joinCost s) t ∧ t.pc = loc base (joinPC s) ∧
      Children s t :=
  Shared.join (Or.inl c) pc span

/-- A lazy draw at a fresh join always selects the left child. -/
theorem Shared.first_child (c : Shared im base) (pc : s.pc = loc base 6)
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
  have inactive : live s = false := by rw [live, empty]; rfl
  have lazy : batch s = false := by rw [batch, mode]; rfl
  have pos := pre.frame
  simp only [joinCost, joinPC, inactive, lazy, Bool.false_eq_true, Bool.false_or, if_false]
    at run next pos
  rw [draw, first, zero, show offset 0 = 0#64 from rfl, BitVec.add_zero] at pos
  rw [loc, Nat.mul_zero, BitVec.add_zero] at next
  exact ⟨t, run, next, pos, pre.toKept⟩

/-- At the first descent, the only relevant fields are the left child,
step and cursor. This applies to either heap base used by the signer. -/
theorem Shared.initial_root (c : Shared im base) (pc : s.pc = base)
    {p : Word} {q : BitVec 32} (ptr : s.getReg .x4 = p) (ref : s.getReg .x6 = p)
    (mode : s.getReg .x7 = 0) (span : Span p 64) (left : s.getWord32 (p + 16) = q)
    (step : s.getWord32 (p + 24) = 0) (cur : s.getWord32 (p + 28) = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = q.zeroExtend 64 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have start : Steps im s 1 1 a := c.segment rootTest rfl (by decide) rfl
    (by rw [loc, Nat.mul_zero, BitVec.add_zero]; exact pc) trivial
  have here : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have atRoot : root s = true := by rw [root, ptr, ref, beq_self_eq_true]
  rw [if_pos atRoot] at here
  have frame : a.getReg .x4 = p := ptr
  have keep : Kept s a := kept rfl rfl
  obtain ⟨t,run,next,pos,after⟩ := c.first_child here frame mode span left step cur
  exact ⟨t,start.trans run,next,pos,keep.trans after⟩

/-- The freshly initialized root frame descends immediately to heap
index two. These three 32-bit reads are the LEFT, STEP and CUR fields. -/
theorem initial_root (c : CodeAt im base code) (pc : s.pc = base)
    (ptr : s.getReg .x4 = 0x92040) (ref : s.getReg .x6 = 0x92040)
    (mode : s.getReg .x7 = 0) (left : s.getWord32 (0x92040 + 16) = 0x92080)
    (step : s.getWord32 (0x92040 + 24) = 0) (cur : s.getWord32 (0x92040 + 28) = 0) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = 0x92080 ∧ Kept s t :=
  Shared.initial_root (Or.inl c) pc ptr ref mode (by unfold Span; decide) left step cur

end Alias29.U2752.TopSeek
