import LeafMarkCode

/-! HT3 instruction slices between the two-way chain test and the
shared HASH header. Offsets are measured from the endpoint test. -/

namespace Alias29.U2752.LeafMark.Fold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2000000

def firstCode : List (BitVec 32) :=
  [0xff348a13, 0x02900a93, 0x41da8ab3, 0x004a3b13, 0x020b1e63]
def middleCode : List (BitVec 32) := [0x006a3b13, 0xffea8a93, 0x000b1863]
def lateCode : List (BitVec 32) := [0xffe00b13, 0x036a8063]
def decCode : List (BitVec 32) := [0xfffa8a93]
def testCode : List (BitVec 32) := [0x03fadb13, 0x000b0e63]
def flipCode : List (BitVec 32) := [0x014a8ab3, 0x001afa93, 0x007a8a93, 0x03c0006f]
def lastCode : List (BitVec 32) := [0x00900a93, 0x0340006f]
def rotateCode : List (BitVec 32) :=
  [0x002a1a13, 0x00630b37, 0x315b0b13, 0x00cb1b13, 0x420b0b13, 0x014b5b33,
   0x00fb7b13, 0x016a8ab3, 0x00700b13, 0x036afab3, 0x001a9a93, 0x00c0006f]
def shiftCode : List (BitVec 32) := [0x001a9a93, 0xfffa8a93]
def leftCode : List (BitVec 32) :=
  [0x01800b13, 0x035b0b33, 0x01cb0b33, 0x000b3a03, 0x03453023, 0x008b3a03,
   0x03453423, 0x010b3a03, 0x001a1a13, 0x0147e7b3, 0xff4a8a93, 0x020a8263]
def rightCode : List (BitVec 32) :=
  [0x018b3a03, 0x03453823, 0x020b3a03, 0x03453c23,
   0x028b3a03, 0x002a1a13, 0x0147e7b3, 0x00c0006f]
def padCode : List (BitVec 32) := [0x02053823, 0x02053c23]

private def code := firstCode ++ middleCode ++ lateCode ++ decCode ++ testCode ++
  flipCode ++ lastCode ++ rotateCode ++ shiftCode ++ leftCode ++ rightCode ++ padCode

def site (m : Mode) (off : Nat) := m.test + BitVec.ofNat 64 off

private theorem at_code (m : Mode) : CodeAt m.image (site m 12) code := by
  cases m <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem part (m : Mode) (i n : Nat) (h : i+n ≤ code.length) :
    CodeAt m.image (site m (12+4*i)) ((code.drop i).take n) := by
  have x := CodeAt.sub (at_code m) i n h
  unfold site at *
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at x
  exact x

theorem first_at (m : Mode) : CodeAt m.image (site m 12) firstCode := part m 0 5 (by decide)
theorem middle_at (m : Mode) : CodeAt m.image (site m 32) middleCode := part m 5 3 (by decide)
theorem late_at (m : Mode) : CodeAt m.image (site m 44) lateCode := part m 8 2 (by decide)
theorem dec_at (m : Mode) : CodeAt m.image (site m 52) decCode := part m 10 1 (by decide)
theorem test_at (m : Mode) : CodeAt m.image (site m 56) testCode := part m 11 2 (by decide)
theorem flip_at (m : Mode) : CodeAt m.image (site m 64) flipCode := part m 13 4 (by decide)
theorem last_at (m : Mode) : CodeAt m.image (site m 80) lastCode := part m 17 2 (by decide)
theorem rotate_at (m : Mode) : CodeAt m.image (site m 88) rotateCode := part m 19 12 (by decide)
theorem shift_at (m : Mode) : CodeAt m.image (site m 136) shiftCode := part m 31 2 (by decide)
theorem left_at (m : Mode) : CodeAt m.image (site m 144) leftCode := part m 33 12 (by decide)
theorem right_at (m : Mode) : CodeAt m.image (site m 192) rightCode := part m 45 8 (by decide)
theorem pad_at (m : Mode) : CodeAt m.image (site m 224) padCode := part m 53 2 (by decide)

abbrev early.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 0xfffffffffffffff3#64))
  let e1 : E := (.bin .sltu e0 (.c 4#64))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (.bin .sub (.c 41#64) (.reg .x29)), r22 := e1 }, [], []⟩, (.ite .ne e1 (.c 0#64) (.c 0x104c#64) (.c 0x1014#64)), .branch, 5, 5⟩
theorem early : (symRun {} firstCode 0x1000 5) = some early.res := by rfl
abbrev middle.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x20) (.c 6#64))
  ⟨⟨{ RegFile.init with r21 := (.bin .add (.reg .x21) (.c 0xfffffffffffffffe#64)), r22 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x1018#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem middle : (symRun {} middleCode 0x1000 3) = some middle.res := by rfl
abbrev late.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r22 := (.c 0xfffffffffffffffe#64) }, [], []⟩, (.ite .eq (.reg .x21) (.c 0xfffffffffffffffe#64) (.c 0x1024#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem late : (symRun {} lateCode 0x1000 2) = some late.res := by rfl
abbrev decStep.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.bin .add (.reg .x21) (.c 0xffffffffffffffff#64)) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem decStep : (symRun {} decCode 0x1000 1) = some decStep.res := by rfl
abbrev test.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x21) (.c 63#64))
  ⟨⟨{ RegFile.init with r22 := e0 }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0x1020#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem test : (symRun {} testCode 0x1000 2) = some test.res := by rfl
abbrev flip.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.bin .add (.bin .and (.bin .add (.reg .x21) (.reg .x20)) (.c 1#64)) (.c 7#64)) }, [], []⟩, (.c 0x1048#64), .jump, 4, 4⟩
theorem flip : (symRun {} flipCode 0x1000 4) = some flip.res := by rfl
abbrev finalPair.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.c 9#64) }, [], []⟩, (.c 0x1038#64), .jump, 2, 2⟩
theorem finalPair : (symRun {} lastCode 0x1000 2) = some finalPair.res := by rfl
abbrev rotate.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x20) (.c 2#64))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (.bin .sll (.bin .remu (.bin .add (.reg .x21) (.bin .and (.bin .srl (.c 0x630315420#64) e0) (.c 15#64))) (.c 7#64)) (.c 1#64)), r22 := (.c 7#64) }, [], []⟩, (.c 0x1038#64), .jump, 12, 15⟩
theorem rotate : (symRun {} rotateCode 0x1000 12) = some rotate.res := by rfl
abbrev shift.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r21 := (.bin .add (.bin .sll (.reg .x21) (.c 1#64)) (.c 0xffffffffffffffff#64)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem shift : (symRun {} shiftCode 0x1000 2) = some shift.res := by rfl
abbrev loadLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .mul (.c 24#64) (.reg .x21))
  let e1 : E := (.bin .add e0 (.reg .x28))
  let e2 : E := (.bin .add e1 (.c 16#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .sll e3 (.c 1#64))
  let e5 : E := (.bin .add (.reg .x21) (.c 0xfffffffffffffff4#64))
  ⟨⟨{ RegFile.init with r15 := (.bin .or (.reg .x15) e4), r20 := e4, r21 := e5, r22 := e1 }, [(⟨(some (.reg .x10)), 40#64⟩, (.ld (.bin .add e1 (.c 8#64)))), (⟨(some (.reg .x10)), 32#64⟩, (.ld e1))], [.ne ⟨(some e1), 16#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .ne ⟨(some e1), 16#64⟩ ⟨(some (.reg .x10)), 40#64⟩, .valid ⟨(some e1), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .ne ⟨(some e1), 8#64⟩ ⟨(some (.reg .x10)), 32#64⟩, .valid ⟨(some e1), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (.ite .eq e5 (.c 0#64) (.c 0x1050#64) (.c 0x1030#64)), .branch, 12, 15⟩
theorem loadLeft : (symRun {noAlias := true} leftCode 0x1000 12) = some loadLeft.res := by rfl
abbrev loadRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x22) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 2#64))
  ⟨⟨{ RegFile.init with r15 := (.bin .or (.reg .x15) e2), r20 := e2 }, [(⟨(some (.reg .x10)), 56#64⟩, (.ld (.bin .add (.reg .x22) (.c 32#64)))), (⟨(some (.reg .x10)), 48#64⟩, (.ld (.bin .add (.reg .x22) (.c 24#64))))], [.ne ⟨(some (.reg .x22)), 40#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .ne ⟨(some (.reg .x22)), 40#64⟩ ⟨(some (.reg .x10)), 56#64⟩, .valid ⟨(some (.reg .x22)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 56#64⟩ 8, .ne ⟨(some (.reg .x22)), 32#64⟩ ⟨(some (.reg .x10)), 48#64⟩, .valid ⟨(some (.reg .x22)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x22)), 24#64⟩ 8]⟩, (.c 0x1028#64), .jump, 8, 8⟩
theorem loadRight : (symRun {noAlias := true} rightCode 0x1000 8) = some loadRight.res := by rfl
abbrev pad.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8]⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem pad : (symRun {} padCode 0x1000 2) = some pad.res := by rfl

#print axioms first_at
#print axioms pad_at
end Alias29.U2752.LeafMark.Fold
