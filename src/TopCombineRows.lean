import TopCombineShared

/-! Ordered child-list walk at the HT3 batch combiner. Exhausting a
right list advances the left cursor. A label match at the root goes
straight to offer. Other matches open the old-pair scan. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {cb : Bool} {im : Image} {base : Word} {s t u : MachineState}

def child (s : MachineState) := read s (s.getReg .x4 + 16)

theorem enter_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 318)
    (f : span (s.getReg .x4) 64) (kids : span (child s) 128) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = addrAt cb base 322 ∧ Kept s t ∧
      t.getReg .x7 = 2 ∧ t.getReg .x28 = child s ∧
      t.getReg .x29 = read s (child s + 48) ∧ t.getReg .x30 = read s (child s + 52) := by
  let a := (s.setReg .x7 2).setPC (addrAt cb base 319)
  let b := (a.setReg .x28 (child s)).setPC (addrAt cb base 320)
  let d := (b.setReg .x29 (read s (child s + 48))).setPC (addrAt cb base 321)
  have mode : Steps im s 1 1 a := c.add 318 .x7 .x0 2 (by cases cb <;> exact ⟨rfl,rfl⟩) pc
  have left : Steps im a 1 1 b := c.load 319 .x28 .x4 16 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (f.access 16 (by decide) (by decide))
  have run := mode.trans left
  have cursor : Steps im b 1 1 d := c.load 320 .x29 .x28 48 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (kids.access 48 (by decide) (by decide))
  have endList := c.load 321 .x30 .x28 52 (by cases cb <;> exact ⟨rfl,rfl⟩) (s := d) rfl
    (kids.access 52 (by decide) (by decide))
  refine ⟨_, ((run.trans cursor).trans endList), rfl, ⟨?_,rfl⟩, rfl, rfl, rfl, rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem enter (c : Code im base) (pc : s.pc = loc base 318)
    (f : span (s.getReg .x4) 64) (kids : span (child s) 128) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = loc base 322 ∧ Kept s t ∧
      t.getReg .x7 = 2 ∧ t.getReg .x28 = child s ∧
      t.getReg .x29 = read s (child s + 48) ∧ t.getReg .x30 = read s (child s + 52) :=
  enter_shared c.flow pc f kids

structure Outer (s t : MachineState) : Prop extends Kept s t where
  mode : t.getReg .x7 = s.getReg .x7
  kids : t.getReg .x28 = s.getReg .x28
  limit : t.getReg .x30 = s.getReg .x30

theorem Outer.trans (a : Outer s t) (b : Outer t u) : Outer s u :=
  ⟨a.toKept.trans b.toKept, b.mode.trans a.mode, b.kids.trans a.kids, b.limit.trans a.limit⟩

def leftMore (s : MachineState) := (s.getReg .x29).ult (s.getReg .x30)

theorem end_left_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 322) (last : leftMore s = false) :
    Steps im s 1 1 (s.setPC (addrAt cb base 351)) := by
  have run := c.test 322 351 .geu .x29 .x30 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) pc
  rw [if_pos (by change (!leftMore s) = true; rw [last]; rfl)] at run
  exact run

theorem end_left (c : Code im base) (pc : s.pc = loc base 322) (last : leftMore s = false) :
    Steps im s 1 1 (s.setPC (loc base 351)) :=
  end_left_shared c.flow pc last

theorem begin_right_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 322) (more : leftMore s = true)
    (kids : span (s.getReg .x28) 128) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = addrAt cb base 324 ∧ Outer s t ∧ t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x31 = read s (s.getReg .x28 + 112) := by
  have run := c.test 322 351 .geu .x29 .x30 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) pc
  rw [if_neg (by change ¬ (!leftMore s) = true; rw [more]; decide)] at run
  have load := c.load 323 .x31 .x28 112 (by cases cb <;> exact ⟨rfl,rfl⟩) (s := s.setPC (addrAt cb base 323)) rfl
    (kids.access 112 (by decide) (by decide))
  refine ⟨_, run.trans load, rfl, ⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem begin_right (c : Code im base) (pc : s.pc = loc base 322) (more : leftMore s = true)
    (kids : span (s.getReg .x28) 128) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = loc base 324 ∧ Outer s t ∧ t.getReg .x29 = s.getReg .x29 ∧
      t.getReg .x31 = read s (s.getReg .x28 + 112) :=
  begin_right_shared c.flow pc more kids

def rightMore (s : MachineState) :=
  (s.getReg .x31).ult (read s (s.getReg .x28 + 116))

def pointed (s : MachineState) (r : Reg) := read s (s.getReg r + 0)
def label (s : MachineState) (r : Reg) := read s (pointed s r + 24)

structure Row (s t : MachineState) : Prop extends Outer s t where
  left : t.getReg .x29 = s.getReg .x29

theorem Row.trans (a : Row s t) (b : Row t u) : Row s u :=
  ⟨a.toOuter.trans b.toOuter, b.left.trans a.left⟩

structure Valid (s : MachineState) : Prop where
  left : span (s.getReg .x29) 4
  right : span (s.getReg .x31) 4
  leftSlot : span (pointed s .x29) 32
  rightSlot : span (pointed s .x31) 32

theorem end_right_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 324)
    (kids : span (s.getReg .x28) 128) (last : rightMore s = false) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = addrAt cb base 322 ∧ Outer s t ∧
      t.getReg .x29 = s.getReg .x29 + 4 := by
  let a := (s.setReg .x8 (read s (s.getReg .x28 + 116))).setPC (addrAt cb base 325)
  have first : Steps im s 1 1 a := c.load 324 .x8 .x28 116 (by cases cb <;> exact ⟨rfl,rfl⟩) pc
    (kids.access 116 (by decide) (by decide))
  have test := c.test 325 349 .geu .x31 .x8 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) (s := a) rfl
  rw [if_pos (by change (!rightMore s) = true; rw [last]; rfl)] at test
  let b := a.setPC (addrAt cb base 349)
  have inc := c.add 349 .x29 .x29 4 (by cases cb <;> exact ⟨rfl,rfl⟩) (s := b) rfl
  have jump := c.jump 350 322 (by cases cb <;> rfl) (s := (b.setReg .x29 (b.getReg .x29 + 4)).setPC
    (addrAt cb base 350)) rfl
  refine ⟨_, ((first.trans test).trans inc).trans jump, rfl, ⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem end_right (c : Code im base) (pc : s.pc = loc base 324)
    (kids : span (s.getReg .x28) 128) (last : rightMore s = false) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = loc base 322 ∧ Outer s t ∧
      t.getReg .x29 = s.getReg .x29 + 4 :=
  end_right_shared c.flow pc kids last

theorem compare_shared (c : Flow im base cb) (pc : s.pc = addrAt cb base 324)
    (kids : span (s.getReg .x28) 128) (more : rightMore s = true) (ok : Valid s) :
    ∃ t, Steps im s 8 8 t ∧
      t.pc = rowAt cb base (if label s .x29 != label s .x31 then 324 else 332) ∧
      Row s t ∧ t.getReg .x31 = s.getReg .x31 + 4 ∧
      t.getReg .x17 = pointed s .x29 ∧ t.getReg .x18 = pointed s .x31 := by
  let a := (s.setReg .x8 (read s (s.getReg .x28 + 116))).setPC (addrAt cb base 325)
  have first : Steps im s 1 1 a := c.load 324 .x8 .x28 116 (by cases cb <;> exact ⟨rfl,rfl⟩) pc
    (kids.access 116 (by decide) (by decide))
  have test := c.test 325 349 .geu .x31 .x8 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) (s := a) rfl
  rw [if_neg (by change ¬ (!rightMore s) = true; rw [more]; decide)] at test
  let b := a.setPC (addrAt cb base 326)
  let d := (b.setReg .x17 (pointed s .x29)).setPC (addrAt cb base 327)
  let e := (d.setReg .x18 (pointed s .x31)).setPC (addrAt cb base 328)
  let f := (e.setReg .x31 (s.getReg .x31 + 4)).setPC (addrAt cb base 329)
  let g := (f.setReg .x8 (label s .x29)).setPC (addrAt cb base 330)
  let h := (g.setReg .x9 (label s .x31)).setPC (addrAt cb base 331)
  have p : Steps im b 1 1 d := c.load 326 .x17 .x29 0 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (ok.left.access 0 (by decide) (by decide))
  have q : Steps im d 1 1 e := c.load 327 .x18 .x31 0 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (ok.right.access 0 (by decide) (by decide))
  have inc : Steps im e 1 1 f := c.add 328 .x31 .x31 4 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
  have l : Steps im f 1 1 g := c.load 329 .x8 .x17 24 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (ok.leftSlot.access 24 (by decide) (by decide))
  have r : Steps im g 1 1 h := c.load 330 .x9 .x18 24 (by cases cb <;> exact ⟨rfl,rfl⟩) rfl
    (ok.rightSlot.access 24 (by decide) (by decide))
  have check := c.test 331 324 .ne .x8 .x9 (by cases cb <;> exact ⟨rfl,rfl,rfl⟩) (s := h) rfl
  refine ⟨_, ((((((first.trans test).trans p).trans q).trans inc).trans l).trans r).trans check,
    rfl, ⟨⟨⟨?_,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl⟩
  intro reg hr
  cases reg <;> first | rfl | exact absurd hr (by decide)

theorem compare (c : Code im base) (pc : s.pc = loc base 324)
    (kids : span (s.getReg .x28) 128) (more : rightMore s = true) (ok : Valid s) :
    ∃ t, Steps im s 8 8 t ∧
      t.pc = loc base (if label s .x29 != label s .x31 then 324 else 332) ∧
      Row s t ∧ t.getReg .x31 = s.getReg .x31 + 4 ∧
      t.getReg .x17 = pointed s .x29 ∧ t.getReg .x18 = pointed s .x31 :=
  compare_shared c.flow pc kids more ok

end Alias29.U2752.TopCombine
