import SymIrAbbrev2752
import MenuChainSpec2752

/-! Executable owner-menu chain from 0x7028 through the return at 0x7160. -/

namespace Alias29.U2752.Signer.MenuChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

def code : List (BitVec 32) :=
  [0x01720eb3, 0x018b0f13, 0x700c0c13, 0x00033683, 0x00833703, 0x01033783, 0x0003b803,
   0x0083b883, 0x0103b903, 0x01820e33, 0x01c53423, 0x03e81313, 0x00653c23, 0x00285313,
   0x03e89393, 0x00736333, 0x02653023, 0x0028d313, 0x03e91393, 0x00736333, 0x03f69393,
   0x00736333, 0x02653423, 0x0016d313, 0x03f71393, 0x00736333, 0x02653823, 0x00175313,
   0x03f79393, 0x00736333, 0x02653c23, 0x00000073, 0x00063683, 0x00863703, 0x01063303,
   0x02337333, 0x00771713, 0x00775713, 0x03931393, 0x00776733, 0x00735793, 0x020e1e13,
   0x020e5e13, 0x0680006f, 0xf00e0e13, 0x01c53423, 0x00053c23, 0x02053023, 0x03f69313,
   0x02653423, 0x0016d313, 0x03f71393, 0x00736333, 0x02653823, 0x00175313, 0x03f79393,
   0x00736333, 0x02653c23, 0x00000073, 0x00063683, 0x00863703, 0x01063303, 0x02337333,
   0x00771713, 0x00775713, 0x03931393, 0x00776733, 0x00735793, 0x08300193, 0x01de1863,
   0x00df3023, 0x00ef3423, 0x00ff3823, 0xf9c266e3, 0x00db3023, 0x00eb3423, 0x00fb3823,
   0x023b3c23, 0x00008067]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem code_at : CodeAt image 28712 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def part (k n : Nat) := (code.drop k).take n

abbrev pairPrep.res : Result :=
  let e0 := (bA (eR .x6) (eC 8))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 1))
  let e3 := (bA (eR .x6) (eC 16))
  let e4 := (.ld e3)
  let e5 := (bL e4 (eC 63))
  let e6 := (bO e2 e5)
  let e7 := (.ld (eR .x6))
  let e8 := (.ld (eR .x7))
  let e9 := (bA (eR .x7) (eC 8))
  let e10 := (.ld e9)
  let e11 := (bA (eR .x7) (eC 16))
  let e12 := (.ld e11)
  let e13 := (bA (eR .x4) (eR .x24))
  let e14 := (bA e13 (eC 0x700))
  ⟨⟨{ RegFile.init with r6 := e6, r7 := e5, r13 := e7, r14 := e1, r15 := e4, r16 := e8, r17 := e10, r18 := e12, r24 := (bA (eR .x24) (eC 0x700)), r28 := e14, r29 := (bA (eR .x4) (eR .x23)), r30 := (bA (eR .x22) (eC 24)) }, [((mA .x10 56), e6), ((mA .x10 48), (bO (bR e7 (eC 1)) (bL e1 (eC 63)))), ((mA .x10 40), (bO (bO (bR e10 (eC 2)) (bL e12 (eC 62))) (bL e7 (eC 63)))), ((mA .x10 32), (bO (bR e8 (eC 2)) (bL e10 (eC 62)))), ((mA .x10 24), (bL e8 (eC 62))), ((mA .x10 8), e14)], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8, .valid (mA .x7 16) 8, .valid (mA .x7 8) 8, .valid (mA .x7 0) 8, .valid (mA .x6 16) 8, .valid (mA .x6 8) 8, .valid (mA .x6 0) 8]⟩, (eC 0x70a4), .fuel, 31, 31⟩
theorem pairPrep : (symRun {} (part 0 31) 28712#64 31) = some pairPrep.res := by rfl
abbrev pairRead.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)), r28 := (bR (bL (eR .x28) (eC 32)) (eC 32)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x713c), .jump, 12, 15⟩
theorem pairRead : (symRun {} (part 32 12) 28840#64 12) = some pairRead.res := by rfl
abbrev unaryPrep.res : Result :=
  let e0 := (bR (eR .x14) (eC 1))
  let e1 := (bL (eR .x15) (eC 63))
  let e2 := (bO e0 e1)
  let e3 := (bA (eR .x28) (eC 0xffffffffffffff00))
  ⟨⟨{ RegFile.init with r6 := e2, r7 := e1, r28 := e3 }, [((mA .x10 56), e2), ((mA .x10 48), (bO (bR (eR .x13) (eC 1)) (bL (eR .x14) (eC 63)))), ((mA .x10 40), (bL (eR .x13) (eC 63))), ((mA .x10 32), (eC 0)), ((mA .x10 24), (eC 0)), ((mA .x10 8), e3)], [.valid (mA .x10 56) 8, .valid (mA .x10 48) 8, .valid (mA .x10 40) 8, .valid (mA .x10 32) 8, .valid (mA .x10 24) 8, .valid (mA .x10 8) 8]⟩, (eC 0x7110), .fuel, 14, 14⟩
theorem unaryPrep : (symRun {} (part 44 14) 28888#64 14) = some unaryPrep.res := by rfl
abbrev unaryRead.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (.bin .remu e1 (eR .x3))
  let e3 := (bL e2 (eC 57))
  ⟨⟨{ RegFile.init with r3 := (eC 131), r6 := e2, r7 := e3, r13 := (.ld (eR .x12)), r14 := (bO (bR (bL (.ld (bA (eR .x12) (eC 8))) (eC 7)) (eC 7)) e3), r15 := (bR e2 (eC 7)) }, [], [.valid (mA .x12 16) 8, .valid (mA .x12 8) 8, .valid (mA .x12 0) 8]⟩, (eC 0x713c), .fuel, 10, 13⟩
theorem unaryRead : (symRun {} (part 59 10) 28948#64 10) = some unaryRead.res := by rfl
abbrev saveMark.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x30)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x30)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x30)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x30)), 16#64⟩ 8, .valid ⟨(some (.reg .x30)), 8#64⟩ 8, .valid ⟨(some (.reg .x30)), 0#64⟩ 8]⟩, (.c 0x714c#64), .fuel, 3, 3⟩
theorem saveMark : (symRun {} (part 70 3) 28992#64 3) = some saveMark.res := by rfl
abbrev finish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x22)), 56#64⟩, (.reg .x3)), (⟨(some (.reg .x22)), 16#64⟩, (.reg .x15)), (⟨(some (.reg .x22)), 8#64⟩, (.reg .x14)), (⟨(some (.reg .x22)), 0#64⟩, (.reg .x13))], [.valid ⟨(some (.reg .x22)), 56#64⟩ 8, .valid ⟨(some (.reg .x22)), 16#64⟩ 8, .valid ⟨(some (.reg .x22)), 8#64⟩ 8, .valid ⟨(some (.reg .x22)), 0#64⟩ 8]⟩, (.bin .and (.reg .x1) (.c 0xfffffffffffffffe#64)), .jump, 5, 5⟩
theorem finish : (symRun {} (part 74 5) 29008#64 5) = some finish.res := by rfl

variable {s t : MachineState} {hdr p : Word} {base d nonce n : Nat}

theorem Span.add (h : Span p n) {k : Nat} (hk : k ≤ n) :
    (p + w k).toNat = p.toNat+k := by
  obtain ⟨al,ok⟩ := h
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem Span.valid (h : Span p n) {k : Nat} (al : k%8 = 0) (hi : k+8 ≤ n) :
    accessValid (p + w k) 8 = true := by
  have eq := h.add (k := k) (by omega)
  obtain ⟨hal,ok⟩ := h
  apply accessValid_of_nat
  · unfold MEMORY_BYTES; omega
  · omega

structure Current (s : MachineState) (x : Triple) : Prop where
  lo : s.getReg .x13 = x.lo
  mid : s.getReg .x14 = x.mid
  hi : s.getReg .x15 = x.hi

def Scratch (s t : MachineState) := ∀ z : Word, Outside z → t.getMem z = s.getMem z

theorem Scratch.trans {u : MachineState} (h : Scratch s t) (g : Scratch t u) :
    Scratch s u := fun z hz => (g z hz).trans (h z hz)

def smallRegs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x28]

end Alias29.U2752.Signer.MenuChain
