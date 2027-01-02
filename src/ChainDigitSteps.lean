import ChainDigitCode

/-! Ordinary steps of the reference routine. At the loop head the
header has no node bits, x16 counts the remaining calls, and the
constant words of the query have already been written. -/

namespace Alias29.U2752.ChainDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def clobber : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16, .x17, .x29, .x30, .x31]

structure Frame (o t : MachineState) : Prop where
  regs : RegsPreserved clobber o t
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → t.getMem w = o.getMem w

structure Value (s : MachineState) (x : Node) : Prop where
  lo : s.getReg .x10 = x.extractLsb' 0 64
  mid : s.getReg .x11 = x.extractLsb' 64 64
  hi : s.getReg .x12 = BitVec.ofNat 64 (high x)

structure Args (s : MachineState) (p : Address) (st n : Nat) (x : Node) : Prop extends Value s x where
  low : s.getReg .x13 = BitVec.ofNat 64 p.low
  tree : s.getReg .x14 = BitVec.ofNat 64 p.tree
  start : s.getReg .x15 = BitVec.ofNat 64 st
  count : s.getReg .x16 = BitVec.ofNat 64 n

structure Output (o : MachineState) (x : Node) (t : MachineState) : Prop
    extends Frame o t, Value t x where
  pc : t.pc = o.getReg .x1 &&& ~~~1#64

structure Stable (o : MachineState) (p : Address) (st n : Nat)
    (s : MachineState) : Prop extends Frame o s where
  mode : s.getReg .x5 = 0
  src : s.getReg .x10 = 4096#64
  len : s.getReg .x11 = 64#64
  dst : s.getReg .x12 = 4160#64
  hdr : s.getReg .x13 = p.header st
  count : s.getReg .x16 = BitVec.ofNat 64 n
  radix : s.getReg .x29 = 131#64
  delta : s.getReg .x30 = 0x200000000#64
  tree : s.getMem 4104#64 = BitVec.ofNat 64 p.tree
  pad4 : s.getMem 4128#64 = 0
  pad5 : s.getMem 4136#64 = 0
  pad6 : s.getMem 4144#64 = 0
  pad7 : s.getMem 4152#64 = 0

structure Inv (o : MachineState) (base : Word) (p : Address) (st n : Nat)
    (x : Node) (s : MachineState) : Prop extends Stable o p st n s where
  pc : s.pc = base + 68#64
  lo : s.getReg .x6 = x.extractLsb' 0 64
  mid : s.getReg .x7 = x.extractLsb' 64 64
  hi : s.getReg .x31 = BitVec.ofNat 64 (high x)

variable {im : Image} {o s : MachineState} {base : Word} {p : Address} {st n : Nat} {x : Node}

theorem keep (s : MachineState) (w : Word) (hw : w.toNat < 4096 ∨ 4192 ≤ w.toNat)
    (xs : SymMem) (bounds : ∀ p ∈ xs, 4096 ≤ (p.1.eval s).toNat ∧ (p.1.eval s).toNat < 4192) :
    memEval s xs w = s.getMem w := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨addr, val⟩ := p
    obtain ⟨lo, hi⟩ := bounds (addr, val) (by simp)
    change 4096 ≤ (addr.eval s).toNat at lo
    change (addr.eval s).toNat < 4192 at hi
    have ne : w ≠ addr.eval s := by rintro rfl; omega
    rw [memEval, if_neg ne]
    exact ih (fun p hp => bounds p (List.mem_cons_of_mem _ hp))

/- In the verifier the three moves fall through to endpoint storage.
The standalone reference continues with a RET. -/
namespace Inline

structure Output (o : MachineState) (base : Word) (x : Node) (t : MachineState) : Prop
    extends Frame o t, Value t x where
  pc : t.pc = base + 156#64

theorem core (hc : CodeAt im base code) : CodeAt im base (code.take 39) := by
  have sub := CodeAt.sub hc 0 39 (by decide)
  rw [Nat.mul_zero,BitVec.add_zero] at sub
  exact sub

theorem enter (hc : CodeAt im base (code.take 39)) (pc : o.pc = base) (args : Args o p st n x)
    (h : st < 128) :
    ∃ s, Steps im o 17 17 s ∧ Inv o base p st n x s := by
  have sub : CodeAt im base setup := by
    have u := CodeAt.sub hc 0 17 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at u
    exact u
  have run := symRun_reloc initRun rfl sub o pc True.intro
  rw [show initRun.res.pc.eval o = 0x1000#64 + 68#64 by rfl, bv_reloc_pc0] at run
  refine ⟨_, run, ⟨⟨⟨SymState.regsPreserved rfl o _, ?_⟩, rfl, rfl, rfl, rfl, ?_,
    args.count, rfl, rfl, args.tree, rfl, rfl, rfl, rfl⟩, rfl, args.lo, args.mid, args.hi⟩⟩
  · intro w hw
    apply keep o w hw
    simp [initRun.res, Addr.eval]
  · change o.getReg .x13 + (o.getReg .x15 <<< (33 : Nat)) = _
    rw [args.low, args.start, header_init p h]

theorem test (hc : CodeAt im base (code.take 39)) (hs : Inv o base p st n x s) (hn : n < 128) :
    Steps im s 1 1 (s.setPC (if n = 0 then base + 144#64 else base + 72#64)) := by
  have hf : fetch im s = some (.base (.BEQ .x16 .x0 76#13)) :=
    CodeAt.fetch_at hc 17 0x04080663#32 rfl s hs.pc
  have flag : (s.getReg .x16 == s.getReg .x0) = true ↔ n = 0 := by
    rw [beq_iff_eq, hs.count]
    change BitVec.ofNat 64 n = 0#64 ↔ _
    constructor
    · intro e
      have v := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at v
      exact v
    · rintro rfl
      rfl
  have step : ordinaryStep s (.base (.BEQ .x16 .x0 76#13)) =
      some (s.setPC (if n = 0 then base + 144#64 else base + 72#64)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, flag, hs.pc, if_true]
    split <;> rw [BitVec.add_assoc] <;> rfl
  exact Steps.step hf step (Steps.refl _)

theorem back (hc : CodeAt im base (code.take 39)) (pc : s.pc = base + 140#64) :
    Steps im s 1 1 (s.setPC (base + 68#64)) := by
  have hf : fetch im s = some (.base (.JAL .x0 (BitVec.ofInt 21 (-72)))) :=
    CodeAt.fetch_at hc 35 0xfb9ff06f#32 rfl s pc
  have step : ordinaryStep s (.base (.JAL .x0 (BitVec.ofInt 21 (-72)))) =
      some (s.setPC (base + 68#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, pc,
      BitVec.add_assoc]
    rfl
  exact Steps.step hf step (Steps.refl _)

theorem leave (hc : CodeAt im base (code.take 39)) (hs : Inv o base p st 0 x s) :
    ∃ t, Steps im s 4 4 t ∧ Output o base x t := by
  have jump : Steps im s 1 1 (s.setPC (base + 144#64)) := test hc hs (by decide)
  have sub : CodeAt im (base + 144#64) finish := CodeAt.sub hc 36 3 (by decide)
  let u := s.setPC (base + 144#64)
  have run := symRun_reloc outRun rfl sub u rfl True.intro
  rw [show outRun.res.pc.eval u = 4108#64 by rfl,
    bv_reloc_off base 144#64 4108#64 156#64 (by decide)] at run
  refine ⟨_, jump.trans run, ⟨⟨?_, ?_⟩, ⟨hs.lo, hs.mid, hs.hi⟩, rfl⟩⟩
  · have regs := SymState.regsPreserved (clob := clobber) (st := outRun.res.st) rfl u (base + 156#64)
    intro r hr
    exact (regs r hr).trans (hs.regs r hr)
  · exact hs.mem

end Inline

theorem enter (hc : CodeAt im base code) (pc : o.pc = base) (args : Args o p st n x)
    (h : st < 128) :
    ∃ s, Steps im o 17 17 s ∧ Inv o base p st n x s :=
  Inline.enter (Inline.core hc) pc args h

theorem test (hc : CodeAt im base code) (hs : Inv o base p st n x s) (hn : n < 128) :
    Steps im s 1 1 (s.setPC (if n = 0 then base + 144#64 else base + 72#64)) :=
  Inline.test (Inline.core hc) hs hn

theorem back (hc : CodeAt im base code) (pc : s.pc = base + 140#64) :
    Steps im s 1 1 (s.setPC (base + 68#64)) :=
  Inline.back (Inline.core hc) pc

theorem leave (hc : CodeAt im base code) (hs : Inv o base p st 0 x s) :
    ∃ t, Steps im s 5 5 t ∧ Output o x t := by
  obtain ⟨t, steps, out⟩ := Inline.leave (Inline.core hc) hs
  exact ⟨_, steps.trans (Steps.of_ret hc 39 rfl t out.pc),
    ⟨⟨out.regs,out.mem⟩,⟨out.lo,out.mid,out.hi⟩,
      congrArg (· &&& ~~~1#64) (out.regs .x1 (by decide))⟩⟩

end Alias29.U2752.ChainDigit
