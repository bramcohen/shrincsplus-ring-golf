import CoverageCode

/-! A relocated coverage call. The two arrays may be in any readable
locations. Neither is written. The load requirements below are on the
input state alone, including when the test returns zero. -/

namespace Alias29.U2752.VerifyCoverage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen Uniform2752.CountScreen.Coverage
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 540000

def clobber : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15]

def digit (l : Nat) (d : (layer l).Word) (i : Fin 9) : Word :=
  .ofNat 64 (d (Fin.natAdd (layer l).plain i))

def Reads (o : MachineState) (addr value : Word) :=
  accessValid addr 8 = true ∧ o.getMem addr = value

def Rows (o : MachineState) (l : Nat) (d : (layer l).Word) :
    Word → Word → List (Fin 9) → Prop
  | _, _, [] => True
  | b, x, i :: is => Reads o (b + 16) (adjusted l i) ∧ Reads o x (digit l d i) ∧
      Rows o l d (b + 8) (x + 8) is

structure Input (o : MachineState) (l : Nat) (d : (layer l).Word) : Prop where
  unit : Reads o (o.getReg .x10) spread
  need : Reads o (o.getReg .x10 + 8) (required l)
  rows : Rows o l d (o.getReg .x10) (o.getReg .x11) (List.finRange 9)

structure Frame (o s : MachineState) : Prop where
  regs : RegsPreserved clobber o s
  mem : ∀ w, s.getMem w = o.getMem w

structure Inv (o : MachineState) (base : Word) (l : Nat) (n : Nat)
    (b x a : Word) (s : MachineState) : Prop extends Frame o s where
  pc : s.pc = if n = 0 then base + 64#64 else base + 16#64
  unit : s.getReg .x5 = spread
  need : s.getReg .x6 = required l
  left : s.getReg .x7 = BitVec.ofNat 64 n
  table : s.getReg .x10 = b
  ptr : s.getReg .x11 = x
  acc : s.getReg .x12 = a

structure Output (o : MachineState) (ok : Bool) (t : MachineState) : Prop
    extends Frame o t where
  pc : t.pc = o.getReg .x1 &&& ~~~1#64
  flag : t.getReg .x12 = if ok then 1 else 0

variable {im : Image} {o s : MachineState} {base b x a : Word}
  {l n : Nat} {d : (layer l).Word} {i : Fin 9}

/- The verifier branches on the result instead of executing RET. The
first 19 words implement the same scan in both versions. -/
namespace Inline

structure Output (o : MachineState) (base : Word) (ok : Bool) (t : MachineState) : Prop
    extends Frame o t where
  pc : t.pc = base + 76#64
  flag : t.getReg .x12 = if ok then 1 else 0

theorem enter (hc : CodeAt im o.pc (code.take 19)) (h : Input o l d) :
    ∃ s, Steps im o 4 4 s ∧ Inv o o.pc l 9 (o.getReg .x10) (o.getReg .x11) 0 s := by
  have sub : CodeAt im o.pc setup := by
    have seg := CodeAt.sub hc 0 4 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at seg
    exact seg
  have ok : initRun.res.obligs o := by
    simp only [Result.obligs, initRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h.need.1, h.unit.1⟩
  have run := symRun_reloc initRun rfl sub o rfl ok
  rw [show initRun.res.pc.eval o = 0x1000#64 + 16#64 by rfl, bv_reloc_pc0] at run
  exact ⟨_, run, ⟨⟨SymState.regsPreserved rfl o _, fun _ => rfl⟩, rfl,
    h.unit.2, h.need.2, rfl, rfl, rfl, rfl⟩⟩

theorem branch (hc : CodeAt im base (code.take 19)) (pc : s.pc = base + 60#64)
    (left : s.getReg .x7 = BitVec.ofNat 64 n) (hn : n < 9) :
    Steps im s 1 1 (s.setPC (if n = 0 then base + 64#64 else base + 16#64)) := by
  have hf : fetch im s = some (.base (.BNE .x7 .x0 0x1fd4#13)) :=
    CodeAt.fetch_at hc 15 0xfc039ae3#32 rfl s pc
  have step : ordinaryStep s (.base (.BNE .x7 .x0 0x1fd4#13)) =
      some (s.setPC (if n = 0 then base + 64#64 else base + 16#64)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, pc, if_true,
      left, show s.getReg .x0 = 0#64 by rfl, BitVec.add_assoc]
    have test : ∀ k < 9, (BitVec.ofNat 64 k != 0#64) = decide (k ≠ 0) := by decide +kernel
    rw [test n hn]
    by_cases e : n = 0 <;> simp [e]
    rfl
  exact .step hf step (.refl _)

theorem advance (hc : CodeAt im base (code.take 19)) (hs : Inv o base l (n+1) b x a s)
    (hn : n < 9) (hb : Reads o (b + 16) (adjusted l i)) (hd : Reads o x (digit l d i))
    (small : d (Fin.natAdd (layer l).plain i) < 54) :
    ∃ t, Steps im s 12 15 t ∧
      Inv o base l n (b+8) (x+8) (a ||| flags l i (digit l d i)) t := by
  have sub : CodeAt im (base + 16#64) body := CodeAt.sub hc 4 11 (by decide)
  have pc : s.pc = base + 16#64 := hs.pc
  have ok : digitRun.res.obligs s := by
    simp only [Result.obligs, digitRun.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hs.table, hs.ptr, BitVec.add_zero]
    exact ⟨hb.1, hd.1⟩
  have run := symRun_reloc digitRun rfl sub s pc ok
  rw [show digitRun.res.pc.eval s = 4140#64 by rfl,
    bv_reloc_off base 16#64 4140#64 60#64 (by decide)] at run
  let u := digitRun.res.st.toState s (base + 60#64)
  have left : u.getReg .x7 = BitVec.ofNat 64 n := by
    change s.getReg .x7 + 0xffffffffffffffff#64 = _
    rw [hs.left, bv_add_neg_one (by omega)]
  refine ⟨_, run.trans (branch hc (s := u) rfl left hn),
    ⟨⟨?_, hs.mem⟩, rfl, hs.unit, hs.need, left, ?_, ?_, ?_⟩⟩
  · have regs : RegsPreserved clobber s u := SymState.regsPreserved rfl s _
    intro r hr
    exact (regs r hr).trans (hs.regs r hr)
  · exact congrArg (· + 8) hs.table
  · exact congrArg (· + 8) hs.ptr
  · change s.getReg .x12 ||| (s.getMem (s.getReg .x10 + 16) +
      delta (s.getMem (s.getReg .x11)) * s.getReg .x5) = _
    rw [hs.acc, hs.table, hs.ptr, hs.unit, hs.mem, hs.mem, hb.2, hd.2, digit, update l i small]

theorem leave (hc : CodeAt im base (code.take 19)) (hs : Inv o base l 0 b x a s) :
    ∃ t, Steps im s 3 3 t ∧ Output o base (a &&& required l == required l) t := by
  have sub : CodeAt im (base + 64#64) finish := CodeAt.sub hc 16 3 (by decide)
  have pc : s.pc = base + 64#64 := hs.pc
  have run := symRun_reloc outRun rfl sub s pc True.intro
  rw [show outRun.res.pc.eval s = 4108#64 by rfl,
    bv_reloc_off base 64#64 4108#64 76#64 (by decide)] at run
  refine ⟨_, run, ⟨⟨?_, hs.mem⟩, rfl, ?_⟩⟩
  · have regs := SymState.regsPreserved (clob := clobber) (st := outRun.res.st) rfl s
      (base + 76#64)
    intro r hr
    exact (regs r hr).trans (hs.regs r hr)
  · change result (s.getReg .x12) (s.getReg .x6) = _
    rw [hs.acc, hs.need, result_eq]

theorem loop (hc : CodeAt im base (code.take 19)) (hl : l < 4) (valid : (layer l).Valid d)
    (is : List (Fin 9)) (hn : is.length ≤ 9) (rows : Rows o l d b x is)
    (hs : Inv o base l is.length b x a s) :
    ∃ t, Steps im s (12 * is.length + 3) (15 * is.length + 3) t ∧
      Output o base (scan l d is a &&& required l == required l) t := by
  induction is generalizing b x a s with
  | nil => exact leave hc hs
  | cons i is ih =>
    obtain ⟨hb, hd, rest⟩ := rows
    have bound := valid.1 (Fin.natAdd (layer l).plain i)
    rw [geometry.2.2 l hl] at bound
    have small : d (Fin.natAdd (layer l).plain i) < 54 := by split_ifs at bound <;> omega
    rw [List.length_cons] at hn hs ⊢
    obtain ⟨u, step, next⟩ := advance hc hs (by omega) hb hd small
    obtain ⟨t, tail, out⟩ := ih (by omega) rest next
    exact ⟨t, (step.trans tail).of_eq (by omega) (by omega), out⟩

theorem run (hc : CodeAt im o.pc (code.take 19)) (hl : l < 4) (valid : (layer l).Valid d)
    (h : Input o l d) : ∃ t, Steps im o 115 142 t ∧ Output o o.pc (wide l d) t := by
  obtain ⟨s, setupSteps, inv⟩ := enter hc h
  obtain ⟨t, steps, out⟩ := loop hc hl valid (List.finRange 9) (by decide) h.rows inv
  exact ⟨t, setupSteps.trans steps, out⟩

end Inline

private theorem core (hc : CodeAt im base code) : CodeAt im base (code.take 19) := by
  have seg := CodeAt.sub hc 0 19 (by decide)
  rw [Nat.mul_zero, BitVec.add_zero] at seg
  exact seg

private theorem ret {ok : Bool} {t : MachineState} (hc : CodeAt im base code)
    (out : Inline.Output o base ok t) : ∃ u, Steps im t 1 1 u ∧ Output o ok u :=
  ⟨_, Steps.of_ret hc 19 rfl t out.pc, ⟨⟨out.regs, out.mem⟩,
    congrArg (· &&& ~~~1#64) (out.regs .x1 (by decide)), out.flag⟩⟩

theorem enter (hc : CodeAt im o.pc code) (h : Input o l d) :
    ∃ s, Steps im o 4 4 s ∧ Inv o o.pc l 9 (o.getReg .x10) (o.getReg .x11) 0 s :=
  Inline.enter (core hc) h

theorem branch (hc : CodeAt im base code) (pc : s.pc = base + 60#64)
    (left : s.getReg .x7 = BitVec.ofNat 64 n) (hn : n < 9) :
    Steps im s 1 1 (s.setPC (if n = 0 then base + 64#64 else base + 16#64)) :=
  Inline.branch (core hc) pc left hn

theorem advance (hc : CodeAt im base code) (hs : Inv o base l (n+1) b x a s)
    (hn : n < 9) (hb : Reads o (b + 16) (adjusted l i)) (hd : Reads o x (digit l d i))
    (small : d (Fin.natAdd (layer l).plain i) < 54) :
    ∃ t, Steps im s 12 15 t ∧
      Inv o base l n (b+8) (x+8) (a ||| flags l i (digit l d i)) t :=
  Inline.advance (core hc) hs hn hb hd small

theorem leave (hc : CodeAt im base code) (hs : Inv o base l 0 b x a s) :
    ∃ t, Steps im s 4 4 t ∧ Output o (a &&& required l == required l) t := by
  obtain ⟨t, st, done⟩ := Inline.leave (core hc) hs
  obtain ⟨u, next, out⟩ := ret hc done
  exact ⟨u, st.trans next, out⟩

theorem loop (hc : CodeAt im base code) (hl : l < 4) (valid : (layer l).Valid d)
    (is : List (Fin 9)) (hn : is.length ≤ 9) (rows : Rows o l d b x is)
    (hs : Inv o base l is.length b x a s) :
    ∃ t, Steps im s (12 * is.length + 4) (15 * is.length + 4) t ∧
      Output o (scan l d is a &&& required l == required l) t := by
  obtain ⟨t, st, done⟩ := Inline.loop (core hc) hl valid is hn rows hs
  obtain ⟨u, next, out⟩ := ret hc done
  exact ⟨u, st.trans next, out⟩

/-- The nine MULs each cost four cycles. The 107 other instructions
include initialization, all loads, the final comparison and RET. -/
theorem run (hc : CodeAt im o.pc code) (hl : l < 4) (valid : (layer l).Valid d)
    (h : Input o l d) : ∃ t, Steps im o 116 143 t ∧ Output o (wide l d) t := by
  obtain ⟨s, setupSteps, inv⟩ := enter hc h
  obtain ⟨t, steps, out⟩ := loop hc hl valid (List.finRange 9) (by decide) h.rows inv
  exact ⟨t, setupSteps.trans steps, out⟩

/-- Ready to use at every in-range decoded rank. -/
theorem decoded (hc : CodeAt im o.pc code) (hl : l < 4) {r : Nat} (hr : r < newNX l)
    (h : Input o l (unrank (layer l) r)) :
    ∃ t, Steps im o 116 143 t ∧ Frame o t ∧ t.pc = o.getReg .x1 &&& ~~~1#64 ∧
      (t.getReg .x12 = 1 ↔ (layer l).Covers (unrank (layer l) r)) := by
  obtain ⟨bounds, sum, _⟩ := unrank_ok hl hr
  have valid : (layer l).Valid (unrank (layer l) r) := ⟨bounds, sum⟩
  obtain ⟨t, steps, out⟩ := run hc hl valid h
  refine ⟨t, steps, out.toFrame, out.pc, ?_⟩
  rw [out.flag, ← wide_iff hl valid]
  cases wide l (unrank (layer l) r) <;> decide

end Alias29.U2752.VerifyCoverage
