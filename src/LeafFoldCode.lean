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

abbrev early.res : Result := eval% ((symRun {} firstCode 0x1000 5).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem early : (symRun {} firstCode 0x1000 5) = some early.res := Eq.refl (some early.res)
#print axioms early
abbrev middle.res : Result := eval% ((symRun {} middleCode 0x1000 3).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem middle : (symRun {} middleCode 0x1000 3) = some middle.res := Eq.refl (some middle.res)
#print axioms middle
abbrev late.res : Result := eval% ((symRun {} lateCode 0x1000 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem late : (symRun {} lateCode 0x1000 2) = some late.res := Eq.refl (some late.res)
#print axioms late
abbrev decStep.res : Result := eval% ((symRun {} decCode 0x1000 1).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem decStep : (symRun {} decCode 0x1000 1) = some decStep.res := Eq.refl (some decStep.res)
#print axioms decStep
abbrev test.res : Result := eval% ((symRun {} testCode 0x1000 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem test : (symRun {} testCode 0x1000 2) = some test.res := Eq.refl (some test.res)
#print axioms test
abbrev flip.res : Result := eval% ((symRun {} flipCode 0x1000 4).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem flip : (symRun {} flipCode 0x1000 4) = some flip.res := Eq.refl (some flip.res)
#print axioms flip
abbrev finalPair.res : Result := eval% ((symRun {} lastCode 0x1000 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem finalPair : (symRun {} lastCode 0x1000 2) = some finalPair.res := Eq.refl (some finalPair.res)
#print axioms finalPair
abbrev rotate.res : Result := eval% ((symRun {} rotateCode 0x1000 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem rotate : (symRun {} rotateCode 0x1000 12) = some rotate.res := Eq.refl (some rotate.res)
#print axioms rotate
abbrev shift.res : Result := eval% ((symRun {} shiftCode 0x1000 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem shift : (symRun {} shiftCode 0x1000 2) = some shift.res := Eq.refl (some shift.res)
#print axioms shift
abbrev loadLeft.res : Result := eval% ((symRun {noAlias := true} leftCode 0x1000 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem loadLeft : (symRun {noAlias := true} leftCode 0x1000 12) = some loadLeft.res := Eq.refl (some loadLeft.res)
#print axioms loadLeft
abbrev loadRight.res : Result := eval% ((symRun {noAlias := true} rightCode 0x1000 8).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem loadRight : (symRun {noAlias := true} rightCode 0x1000 8) = some loadRight.res := Eq.refl (some loadRight.res)
#print axioms loadRight
abbrev pad.res : Result := eval% ((symRun {} padCode 0x1000 2).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem pad : (symRun {} padCode 0x1000 2) = some pad.res := Eq.refl (some pad.res)
#print axioms pad

#print axioms first_at
#print axioms pad_at
end Alias29.U2752.LeafMark.Fold
