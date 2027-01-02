import LowerLeafSetup
import LeafFoldCode

/-! The two variants of the absorbing-chain selector in the lower
signer leaves. HT1 reuses the HT3 words. HT0 and HT2 have six plain
pairs and never branch to a padding store. -/
namespace Alias29.U2752.LowerFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open LeafMark.Fold

abbrev w (n : Nat) := BitVec.ofNat 64 n
def variant {α : Type} (l : Layer) (even odd : α) : α :=
  match l with | .ht1 => odd | _ => even

def start : Layer → Word | .ht0 => 0x3f98 | .ht1 => 0x4ab0 | .ht2 => 0x55b4
def finish : Layer → Word | .ht0 => 0x4060 | .ht1 => 0x4b8c | .ht2 => 0x567c
def plain (l : Layer) : Nat := variant l 12 13
def rounds (l : Layer) : Nat := variant l 53 42
def pairs (l : Layer) : Nat := variant l 6 7
def site (l : Layer) (i : Nat) := start l + w (4*i)

def firstEven : List (BitVec 32) :=
  [0xff448a13,0x03400a93,0x41da8ab3,0x004a3b13,0x020b1e63]
def flipEven : List (BitVec 32) := [0x014a8ab3,0x001afa93,0x006a8a93,0x03c0006f]
def lastEven : List (BitVec 32) := [0x00800a93,0x0340006f]
def rotateEven : List (BitVec 32) :=
  [0x002a1a13,0x00420b37,0x415b0b13,0x00cb1b13,0x320b0b13,0x014b5b33,
   0x00fb7b13,0x016a8ab3,0x00600b13,0x036afab3,0x001a9a93,0x00c0006f]
def shiftEven : List (BitVec 32) := [0x001a9a93,0x000a8a93]

def code (l : Layer) :=
  variant l firstEven firstCode ++ middleCode ++ lateCode ++ decCode ++ testCode ++
  variant l flipEven flipCode ++ variant l lastEven lastCode ++
  variant l rotateEven rotateCode ++ variant l shiftEven shiftCode ++
  variant l (leftCode.take 10 ++ rightCode.take 7) (leftCode ++ rightCode ++ padCode)

theorem at_code (l : Layer) : CodeAt image (start l) (code l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem part (l : Layer) (i n : Nat) (h : i+n ≤ (code l).length) :
    CodeAt image (site l i) (((code l).drop i).take n) :=
  CodeAt.sub (at_code l) i n h

theorem first_at (l : Layer) : CodeAt image (site l 0) (variant l firstEven firstCode) := by
  cases l <;> exact part _ 0 5 (by decide)
theorem middle_at (l : Layer) : CodeAt image (site l 5) middleCode := by
  cases l <;> exact part _ 5 3 (by decide)
theorem late_at (l : Layer) : CodeAt image (site l 8) lateCode := by
  cases l <;> exact part _ 8 2 (by decide)
theorem dec_at (l : Layer) : CodeAt image (site l 10) decCode := by
  cases l <;> exact part _ 10 1 (by decide)
theorem test_at (l : Layer) : CodeAt image (site l 11) testCode := by
  cases l <;> exact part _ 11 2 (by decide)
theorem flip_at (l : Layer) : CodeAt image (site l 13) (variant l flipEven flipCode) := by
  cases l <;> exact part _ 13 4 (by decide)
theorem last_at (l : Layer) : CodeAt image (site l 17) (variant l lastEven lastCode) := by
  cases l <;> exact part _ 17 2 (by decide)
theorem rotate_at (l : Layer) : CodeAt image (site l 19) (variant l rotateEven rotateCode) := by
  cases l <;> exact part _ 19 12 (by decide)
theorem shift_at (l : Layer) : CodeAt image (site l 31) (variant l shiftEven shiftCode) := by
  cases l <;> exact part _ 31 2 (by decide)

def leftLen (l : Layer) : Nat := variant l 10 12
def rightLen (l : Layer) : Nat := variant l 7 8

theorem left_at (l : Layer) : CodeAt image (site l 33) (leftCode.take (leftLen l)) := by
  cases l
  case ht1 => exact part .ht1 33 12 (by decide)
  all_goals exact part _ 33 10 (by decide)
theorem right_at (l : Layer) :
    CodeAt image (site l (33+leftLen l)) (rightCode.take (rightLen l)) := by
  cases l
  case ht1 => exact part .ht1 45 8 (by decide)
  all_goals exact part _ 43 7 (by decide)
theorem pad_at : CodeAt image (site .ht1 53) padCode := part .ht1 53 2 (by decide)

abbrev evenEarly.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xfffffffffffffff4#64))
  let e1 : E := (.bin .sltu e0 (.c 4#64))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (.bin .sub (.c 52#64) (.reg .x29)), r22 := e1 }, [], []⟩, (.ite .ne e1 (.c 0#64) (.c 0x104c#64) (.c 0x1014#64)), .branch, 5, 5⟩
theorem evenEarly : (symRun {} firstEven 0x1000 5) = some evenEarly.res := by rfl
abbrev evenFlip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.bin .add (.bin .and (.bin .add (.reg .x21) (.reg .x20)) (.c 1#64)) (.c 6#64)) }, [], []⟩, (.c 0x1048#64), .jump, 4, 4⟩
theorem evenFlip : (symRun {} flipEven 0x1000 4) = some evenFlip.res := by rfl
abbrev evenLast.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.c 8#64) }, [], []⟩, (.c 0x1038#64), .jump, 2, 2⟩
theorem evenLast : (symRun {} lastEven 0x1000 2) = some evenLast.res := by rfl
abbrev evenRotate.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x20) (.c 2#64))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (.bin .sll (.bin .remu (.bin .add (.reg .x21) (.bin .and (.bin .srl (.c 0x420415320#64) e0) (.c 15#64))) (.c 6#64)) (.c 1#64)), r22 := (.c 6#64) }, [], []⟩, (.c 0x1038#64), .jump, 12, 15⟩
theorem evenRotate : (symRun {} rotateEven 0x1000 12) = some evenRotate.res := by rfl
abbrev evenShift.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.bin .sll (.reg .x21) (.c 1#64)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem evenShift : (symRun {} shiftEven 0x1000 2) = some evenShift.res := by rfl
abbrev evenLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.c 24#64) (.reg .x21))
  let e1 : E := (.bin .add e0 (.reg .x28))
  let e2 : E := (.bin .add e1 (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .sll e3 (.c 1#64))
  ⟨⟨{ RegFile.init with r15 := (.bin .or (.reg .x15) e4), r20 := e4, r22 := e1 }, [(⟨(some (.reg .x10)), 40#64⟩, (.ld (.bin .add e1 (.c 8#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.ld e1))], [.ne ⟨(some e1), 16#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e1), 16#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e1), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some e1), 8#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (.c 0x1028#64), .fuel, 10, 13⟩
theorem evenLeft : (symRun { noAlias := true } (leftCode.take 10) 0x1000 10) = some evenLeft.res := by rfl
abbrev evenRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 2#64))
  ⟨⟨{ RegFile.init with r15 := (.bin .or (.reg .x15) e2), r20 := e2 }, [(⟨(some (.reg .x10)), 56#64⟩, (.ld (.bin .add (.reg .x22) (.c 32#64)))), (⟨(some (.reg .x10)), 48#64⟩, (.ld (.bin .add (.reg .x22) (.c 24#64))))], [.ne ⟨(some (.reg .x22)), 40#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .ne ⟨(some (.reg .x22)), 40#64⟩ ⟨(some (.reg .x10)), 56#64⟩, .valid ⟨(some (.reg .x22)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 56#64⟩ 8, .ne ⟨(some (.reg .x22)), 32#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .valid ⟨(some (.reg .x22)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x22)), 24#64⟩ 8]⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem evenRight : (symRun { noAlias := true } (rightCode.take 7) 0x1000 7) = some evenRight.res := by rfl

#print axioms at_code
end Alias29.U2752.LowerFold
