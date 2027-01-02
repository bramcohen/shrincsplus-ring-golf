import DigitScanCode

/-! §3.4. One relocatable half-decoder. Each descriptor contains an
aligned row pointer and its digit width, in that order. The two loads
supply the operands for the existing 13-instruction digit scan. The
caller stores one word per digit and leaves x11 and x14 alone for the
other half. A zero count skips all loads and stores. -/

namespace Alias29.U2752.DigitCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 6000

def code : List (BitVec 32) := [
  0x040a8a63,  -- beq  x21, x0, return
  0x0009b403,  -- loop: ld x8, 0(x19)
  0x0089b803]  -- ld   x16, 8(x19)
  ++ DigitScan.code ++ [
  0x012a3023,  -- sd   x18, 0(x20)
  0x008a0a13,  -- addi x20, x20, 8
  0x01098993,  -- addi x19, x19, 16
  0xfffa8a93,  -- addi x21, x21, -1
  0xfa0a9ae3,  -- bne  x21, x0, loop
  0x00008067]  -- return: jalr x0, x1, 0

theorem code_length : code.length = 22 := rfl

def clobber : List Reg := [.x8,.x10,.x13,.x15,.x16,.x17,.x18,.x19,.x20,.x21]

structure Cursors (s : MachineState) (desc out n : Nat) : Prop where
  source : s.getReg .x19 = BitVec.ofNat 64 desc
  target : s.getReg .x20 = BitVec.ofNat 64 out
  count : s.getReg .x21 = BitVec.ofNat 64 n

def loopPC (pc : Word) (n : Nat) := if n = 0 then pc + 84#64 else pc + 4#64

variable {im : Image} {s : MachineState} {pc : Word} {desc out n : Nat}

private theorem zero_iff (bound : n < 2^64) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, bv_ofNat_toNat_of_lt bound]
  rfl

theorem enter (hc : CodeAt im s.pc code) (bounds : n < 2^64)
    (count : s.getReg .x21 = BitVec.ofNat 64 n) :
    Steps im s 1 1 (s.setPC (loopPC s.pc n)) := by
  have op : fetch im s = some (.base (.BEQ .x21 .x0 84)) :=
    (hc.fetch s rfl).trans rfl
  refine .step op ?_ (.refl _)
  simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true,
    count, show s.getReg .x0 = 0#64 by rfl, beq_iff_eq, zero_iff bounds, loopPC]
  split <;> rfl

private theorem access {a : Nat} (aligned : a % 8 = 0) (fits : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  apply accessValid_of_nat
  all_goals
    unfold MEMORY_BYTES at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    assumption

abbrev readRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.ld (.reg .x19)), r16 := (.ld (.bin .add (.reg .x19) (.c 8#64))) }, [], [.valid ⟨(some (.reg .x19)), 8#64⟩ 8, .valid ⟨(some (.reg .x19)), 0#64⟩ 8]⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem readRun : (symRun {} ((code.drop 1).take 2) 4096#64 2) = some readRun.res := by rfl
abbrev saveRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x21) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r19 := (.bin .add (.reg .x19) (.c 16#64)), r20 := (.bin .add (.reg .x20) (.c 8#64)), r21 := e0 }, [(⟨(some (.reg .x20)), 0#64⟩, (.reg .x18))], [.valid ⟨(some (.reg .x20)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0xfc4#64) (.c 0x1014#64)), .branch, 5, 5⟩
theorem saveRun : (symRun {} ((code.drop 16).take 5) 4096#64 5) = some saveRun.res := by rfl

theorem read (hc : CodeAt im pc code) (here : s.pc = pc + 4#64)
    (ptr : s.getReg .x19 = BitVec.ofNat 64 desc)
    (aligned : desc % 8 = 0) (fits : desc + 16 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc + 12#64 ∧
      RegsPreserved [.x8,.x16] s t ∧ (∀ w, t.getMem w = s.getMem w) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 desc) ∧
      t.getReg .x16 = s.getMem (BitVec.ofNat 64 (desc + 8)) := by
  have step := symRun_reloc readRun rfl (CodeAt.sub hc 1 2 (by decide)) s here (by
    change accessValid (s.getReg .x19 + 8#64) 8 = true ∧
      accessValid (s.getReg .x19 + 0#64) 8 = true
    rw [ptr, BitVec.add_zero, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact ⟨access (by omega) (by omega), access aligned (by omega)⟩)
  refine ⟨_, step, ?_, SymState.regsPreserved rfl _ _,
    fun _ => rfl, ?_, ?_⟩
  · simp only [readRun.res, E.eval]
    exact bv_reloc_off pc 4#64 _ _ rfl
  · change s.getMem (s.getReg .x19) = _
    rw [ptr]
  · change s.getMem (s.getReg .x19 + 8#64) = _
    rw [ptr, BitVec.ofNat_add]

theorem save (hc : CodeAt im pc code) (here : s.pc = pc + 64#64)
    (cur : Cursors s desc out (n+1)) (room : n < 2^64)
    (aligned : out % 8 = 0) (fits : out + 8 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = loopPC pc n ∧
      RegsPreserved [.x19,.x20,.x21] s t ∧ Cursors t (desc+16) (out+8) n ∧
      ∀ w, t.getMem w = if w = BitVec.ofNat 64 out then s.getReg .x18 else s.getMem w := by
  have step := symRun_reloc saveRun rfl (CodeAt.sub hc 16 5 (by decide)) s here (by
    change accessValid (s.getReg .x20 + 0#64) 8 = true
    rw [cur.target, BitVec.add_zero]
    exact access aligned fits)
  have dec : s.getReg .x21 + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
    rw [cur.count, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have dst : saveRun.res.pc.eval s + (pc + 64#64 - 4096#64) = loopPC pc n := by
    simp only [saveRun.res, E.eval, CmpOp.eval, BinOp.eval, bne_iff_ne, dec,
      ne_eq, zero_iff room, loopPC]
    split_ifs <;> exact bv_reloc_off pc 64#64 _ _ rfl
  refine ⟨_, step, dst, SymState.regsPreserved rfl _ _, ⟨?_, ?_, dec⟩, ?_⟩
  · change s.getReg .x19 + 16#64 = _
    rw [cur.source, BitVec.ofNat_add]
  · change s.getReg .x20 + 8#64 = _
    rw [cur.target, BitVec.ofNat_add]
  · intro w
    change (if w = s.getReg .x20 + 0#64 then s.getReg .x18 else s.getMem w) = _
    rw [cur.target, BitVec.add_zero]

#print axioms enter
#print axioms read
#print axioms save
end Alias29.U2752.DigitCaller
