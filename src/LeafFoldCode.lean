import SymIrAbbrev2752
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

abbrev early.res : Result :=
  let e0 := (bA (eR .x9) (eC 0xfffffffffffffff3))
  let e1 := (.bin .sltu e0 (eC 4))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (bS (eC 41) (eR .x29)), r22 := e1 }, [], []⟩, (.ite .ne e1 (eC 0) (eC 0x104c) (eC 0x1014)), .branch, 5, 5⟩
theorem early : (symRun {} firstCode 0x1000 5) = some early.res := by rfl
abbrev middle.res : Result :=
  let e0 := (.bin .sltu (eR .x20) (eC 6))
  ⟨⟨{ RegFile.init with r21 := (bA (eR .x21) (eC 0xfffffffffffffffe)), r22 := e0 }, [], []⟩, (.ite .ne e0 (eC 0) (eC 0x1018) (eC 0x100c)), .branch, 3, 3⟩
theorem middle : (symRun {} middleCode 0x1000 3) = some middle.res := by rfl
abbrev late.res : Result :=
  ⟨⟨{ RegFile.init with r22 := (eC 0xfffffffffffffffe) }, [], []⟩, (.ite .eq (eR .x21) (eC 0xfffffffffffffffe) (eC 0x1024) (eC 0x1008)), .branch, 2, 2⟩
theorem late : (symRun {} lateCode 0x1000 2) = some late.res := by rfl
abbrev decStep.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (bA (eR .x21) (eC 0xffffffffffffffff)) }, [], []⟩, (eC 0x1004), .fuel, 1, 1⟩
theorem decStep : (symRun {} decCode 0x1000 1) = some decStep.res := by rfl
abbrev test.res : Result :=
  let e0 := (bR (eR .x21) (eC 63))
  ⟨⟨{ RegFile.init with r22 := e0 }, [], []⟩, (.ite .eq e0 (eC 0) (eC 0x1020) (eC 0x1008)), .branch, 2, 2⟩
theorem test : (symRun {} testCode 0x1000 2) = some test.res := by rfl
abbrev flip.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (bA (bN (bA (eR .x21) (eR .x20)) (eC 1)) (eC 7)) }, [], []⟩, (eC 0x1048), .jump, 4, 4⟩
theorem flip : (symRun {} flipCode 0x1000 4) = some flip.res := by rfl
abbrev finalPair.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (eC 9) }, [], []⟩, (eC 0x1038), .jump, 2, 2⟩
theorem finalPair : (symRun {} lastCode 0x1000 2) = some finalPair.res := by rfl
abbrev rotate.res : Result :=
  let e0 := (bL (eR .x20) (eC 2))
  ⟨⟨{ RegFile.init with r20 := e0, r21 := (bL (.bin .remu (bA (eR .x21) (bN (bR (eC 0x630315420) e0) (eC 15))) (eC 7)) (eC 1)), r22 := (eC 7) }, [], []⟩, (eC 0x1038), .jump, 12, 15⟩
theorem rotate : (symRun {} rotateCode 0x1000 12) = some rotate.res := by rfl
abbrev shift.res : Result :=
  ⟨⟨{ RegFile.init with r21 := (bA (bL (eR .x21) (eC 1)) (eC 0xffffffffffffffff)) }, [], []⟩, (eC 0x1008), .fuel, 2, 2⟩
theorem shift : (symRun {} shiftCode 0x1000 2) = some shift.res := by rfl
abbrev loadLeft.res : Result :=
  let e0 := (bM (eC 24) (eR .x21))
  let e1 := (bA e0 (eR .x28))
  let e2 := (bA e1 (eC 16))
  let e3 := (.ld e2)
  let e4 := (bL e3 (eC 1))
  let e5 := (bA (eR .x21) (eC 0xfffffffffffffff4))
  ⟨⟨{ RegFile.init with r15 := (bO (eR .x15) e4), r20 := e4, r21 := e5, r22 := e1 }, [((mA .x10 40), (.ld (bA e1 (eC 8)))), ((mA .x10 32), (.ld e1))], [.ne ⟨(some e1), 16#64⟩ (mA .x10 32), .ne ⟨(some e1), 16#64⟩ (mA .x10 40), .valid ⟨(some e1), 16#64⟩ 8, .valid (mA .x10 40) 8, .ne ⟨(some e1), 8#64⟩ (mA .x10 32), .valid ⟨(some e1), 8#64⟩ 8, .valid (mA .x10 32) 8, .valid ⟨(some e1), 0#64⟩ 8]⟩, (.ite .eq e5 (eC 0) (eC 0x1050) (eC 0x1030)), .branch, 12, 15⟩
theorem loadLeft : (symRun {noAlias := true} leftCode 0x1000 12) = some loadLeft.res := by rfl
abbrev loadRight.res : Result :=
  let e0 := (bA (eR .x22) (eC 40))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 2))
  ⟨⟨{ RegFile.init with r15 := (bO (eR .x15) e2), r20 := e2 }, [((mA .x10 56), (.ld (bA (eR .x22) (eC 32)))), ((mA .x10 48), (.ld (bA (eR .x22) (eC 24))))], [.ne (mA .x22 40) (mA .x10 48), .ne (mA .x22 40) (mA .x10 56), .valid (mA .x22 40) 8, .valid (mA .x10 56) 8, .ne (mA .x22 32) (mA .x10 48), .valid (mA .x22 32) 8, .valid (mA .x10 48) 8, .valid (mA .x22 24) 8]⟩, (eC 0x1028), .jump, 8, 8⟩
theorem loadRight : (symRun {noAlias := true} rightCode 0x1000 8) = some loadRight.res := by rfl
abbrev pad.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8]⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem pad : (symRun {} padCode 0x1000 2) = some pad.res := by rfl

#print axioms first_at
#print axioms pad_at
end Alias29.U2752.LeafMark.Fold
