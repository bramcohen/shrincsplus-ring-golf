import TopSeekDispatch

/-! Restore a suspended parent, check batch lengths and set up the
range of possible partners for the next draw. -/

namespace Alias29.U2752.TopSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

variable {im : Image} {base : Word} {s t : MachineState}

def first (s : MachineState) (p : Word) := (extractWord32 (s.getMem p) 0).zeroExtend 64

theorem first_eq (s : MachineState) (p : Word) : first s p = word s p 0 := by
  change _ = (extractWord32 (s.getMem (p + 0#64)) 0).zeroExtend 64
  rw [BitVec.add_zero]; rfl

/-- A newly completed child resumes the parent's draw. The saved parent
address comes from offset 20 of the child's frame. -/
theorem Shared.resume (c : Shared im base) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) := by
  have run := c.segment parent rfl (by decide) rfl pc (by
    simp only [Result.obligs, parent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨sibling.1, sibling.load 0 (by decide) (by decide),
      par.1, par.load 24 (by decide) (by decide), child.1, child.load 20 (by decide) (by decide)⟩)
  exact ⟨_, run, dest (x := 0x1018) rfl (by decide), kept rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem resume (c : CodeAt im base code) (pc : s.pc = loc base 18)
    (child : Span (s.getReg .x4) 64) (par : Span (field s 20) 64)
    (sibling : Span (s.getReg .x4 ^^^ 64) 64) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = loc base 24 ∧ Kept s t ∧
      t.getReg .x4 = field s 20 ∧ t.getReg .x9 = s.getReg .x4 ∧
      t.getReg .x8 = s.getReg .x4 ^^^ 64 ∧
      t.getReg .x13 = word s (field s 20) 24 ∧
      t.getReg .x14 = side (word s (field s 20) 24) ∧
      t.getReg .x16 = first s (s.getReg .x4 ^^^ 64) :=
  Shared.resume (Or.inl c) pc child par sibling

def startAt (s : MachineState) (r : Reg) := first s (s.getReg r)
def complete (s : MachineState) (r : Reg) := word s (s.getReg r) 44

def total (s : MachineState) :=
  (complete s .x8 - startAt s .x8 + complete s .x9 - startAt s .x9) >>> (5 : Nat)

def done (s : MachineState) := !(s.getReg .x13).ult (total s)

/-- Registers passed from the child lookup to the range computation. -/
structure Row (s t : MachineState) : Prop extends Kept s t where
  frame : t.getReg .x4 = s.getReg .x4
  other : t.getReg .x8 = s.getReg .x8
  draw : t.getReg .x9 = s.getReg .x9
  step : t.getReg .x13 = s.getReg .x13
  side : t.getReg .x14 = s.getReg .x14

theorem batch_draw (c : CodeAt im base code) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    let k := if done s then 9 else 10
    ∃ t, Steps im s k k t ∧ t.pc = loc base (if done s then 159 else 24) ∧
      Row s t ∧ t.getReg .x16 = startAt s .x8 ∧ t.getReg .x20 = total s := by
  let a := out base 55 totals.res s
  have run : Steps im s 9 9 a := segment c totals rfl (by decide) pc (by
    simp only [Result.obligs, totals.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨d.load 0 (by decide) (by decide), d.1, d.load 44 (by decide) (by decide),
      p.load 44 (by decide) (by decide), p.1, p.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if done s then 159 else 64) :=
    branch 0x11a0 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  split <;> rename_i h
  · rw [if_pos h] at ap
    exact ⟨_, run, ap, ⟨keep, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · rw [if_neg h] at ap
    have jump := segment c back rfl (by decide) ap trivial
    exact ⟨_, run.trans jump, dest (x := 0xf60) rfl (by decide),
      ⟨keep.trans (kept rfl rfl), rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

def displacement (s : MachineState) := (s.getReg .x13 >>> (1 : Nat)) <<< (5 : Nat)
def current (s : MachineState) := startAt s .x9 + displacement s
def limit (s : MachineState) :=
  startAt s .x8 + displacement s + (s.getReg .x14 <<< (5 : Nat))

def long (s : MachineState) := !(current s).ult (complete s .x9)
def within (s : MachineState) := (limit s).ult (complete s .x8)
def rowCost (s : MachineState) :=
  if batch s then (if long s then 11 else if within s then 13 else 14) else 9
def rowPC (s : MachineState) := if batch s && long s then 51 else 38
def clipped (s : MachineState) :=
  if batch s && !long s && !within s then complete s .x8 else limit s

structure Range (s t : MachineState) : Prop extends Row s t where
  cursor : t.getReg .x16 = s.getReg .x16
  drawPtr : t.getReg .x20 = current s
  stop : t.getReg .x22 = clipped s

/-- The first pass scans the entire initial range. In batch mode
first reject an out-of-range draw, then clip the partner end. -/
theorem Shared.range (c : Shared im base) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    ∃ t, Steps im s (rowCost s) (rowCost s) t ∧ t.pc = loc base (rowPC s) ∧ Range s t := by
  let a := out base 24 starts.res s
  have run : Steps im s 9 9 a := c.segment starts rfl (by decide) rfl pc (by
    simp only [Result.obligs, starts.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨p.1, p.load 0 (by decide) (by decide), d.1, d.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x7 == 0 then 38 else 33) :=
    branch 0x1038 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases h : s.getReg .x7 = 0
  · simp only [rowCost, rowPC, batch, h, bne_self_eq_false, beq_self_eq_true, Bool.false_and,
      Bool.false_eq_true, if_false, if_true] at ap ⊢
    refine ⟨_, run, ap, ⟨keep, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    simp only [clipped, batch, h, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
    rfl
  have mode : batch s = true := bne_iff_ne.mpr h
  rw [if_neg (mt beq_iff_eq.mp h)] at ap
  let b := out base 33 checkDraw.res a
  have check : Steps im a 2 2 b := c.segment checkDraw rfl (by decide) rfl ap (by
    simp only [Result.obligs, checkDraw.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨d.1, d.load 44 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if long s then 51 else 35) :=
    branch 0x1048 0x1008 rfl (by decide) (by decide)
  have keepB := keep.trans (show Kept a b from kept rfl rfl)
  by_cases big : long s = true
  · simp only [rowCost, rowPC, mode, big, Bool.true_and, if_true] at bp ⊢
    refine ⟨_, run.trans check, bp, ⟨keepB, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    simp only [clipped, mode, big, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, if_false]
    rfl
  rw [if_neg big] at bp
  let u := out base 35 checkEnd.res b
  have cmp : Steps im b 2 2 u := c.segment checkEnd rfl (by decide) rfl bp (by
    simp only [Result.obligs, checkEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨p.1, p.load 44 (by decide) (by decide)⟩)
  have up : u.pc = loc base (if within s then 38 else 37) :=
    branch 0x100c 0x1008 rfl (by decide) (by decide)
  have keepU := keepB.trans (show Kept b u from kept rfl rfl)
  have small := Bool.eq_false_iff.mpr big
  simp only [rowCost, rowPC, mode, small, Bool.true_and, Bool.false_eq_true, if_false, if_true]
  by_cases ok : within s = true
  · rw [if_pos ok] at up ⊢
    refine ⟨_, (run.trans check).trans cmp, up, ⟨keepU,rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,?_⟩
    simp only [clipped, mode, small, ok, Bool.not_true, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, if_false]
    rfl
  rw [if_neg ok] at up ⊢
  have last := c.segment clip rfl (by decide) rfl up trivial
  refine ⟨_, ((run.trans check).trans cmp).trans last, dest (x := 0x1004) rfl (by decide),
    ⟨keepU.trans (kept rfl rfl),rfl,rfl,rfl,rfl,rfl⟩, rfl,rfl,?_⟩
  rw [clipped, if_pos (by simp [mode, small, Bool.eq_false_iff.mpr ok])]
  rfl

theorem range (c : CodeAt im base code) (pc : s.pc = loc base 24)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    ∃ t, Steps im s (rowCost s) (rowCost s) t ∧ t.pc = loc base (rowPC s) ∧ Range s t :=
  Shared.range (Or.inl c) pc p d

end Alias29.U2752.TopSeek
