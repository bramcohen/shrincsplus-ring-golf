import SymIrAbbrev2752
import SignImage2752
import Alias29StartBase
import Alias29RvPath

/-! The setup, one heap visit and the back edge of `save_top` in
generators/sign_image_2752.py, checked against the 2,752 signer. -/

namespace Alias29.U2752.Signer.SaveTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def seedCode : List (BitVec 32) :=
  [0x000501b7, 0x0511a023, 0x0721a023, 0x00200213]

def readCode : List (BitVec 32) := [0x00521293, 0x00518333, 0x00036383]

def moveCode : List (BitVec 32) :=
  [0x0003b503, 0x00a33023, 0x0083b503, 0x00a33423, 0x0103b503, 0x00a33823,
   0x19c00593, 0x02b27063]

def linkCode : List (BitVec 32) :=
  [0x005302b3, 0x00a2a023, 0x02055513, 0x02a2a023, 0x00532823, 0x02028293, 0x00532a23]

def nextCode : List (BitVec 32) := [0x00120213, 0x33800593, 0xfab268e3]

private def code := seedCode ++ readCode ++ moveCode ++ linkCode ++ nextCode

private theorem code_at : CodeAt image 0x1018 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seed_at : CodeAt image 0x1018 seedCode := CodeAt.sub code_at 0 4 (by decide)
theorem read_at : CodeAt image 0x1028 readCode := CodeAt.sub code_at 4 3 (by decide)
theorem move_at : CodeAt image 0x1034 moveCode := CodeAt.sub code_at 7 8 (by decide)
theorem link_at : CodeAt image 0x1054 linkCode := CodeAt.sub code_at 15 7 (by decide)
theorem next_at : CodeAt image 0x1070 nextCode := CodeAt.sub code_at 22 3 (by decide)

abbrev seed.res : Result :=
  ⟨⟨{ RegFile.init with r3 := (eC 0x50000), r4 := (eC 2) }, [(⟨none, 0x50060#64⟩, (.bin (.st .w 0) (.ld (eC 0x50060)) (eR .x18))), (⟨none, 0x50040#64⟩, (.bin (.st .w 0) (.ld (eC 0x50040)) (eR .x17)))], []⟩, (eC 0x1028), .fuel, 4, 4⟩
theorem seed : (symRun {} seedCode 0x1018 4) = some seed.res := by rfl
abbrev pointers.res : Result :=
  let e0 := (bL (eR .x4) (eC 5))
  let e1 := (bA (eR .x3) e0)
  ⟨⟨{ RegFile.init with r5 := e0, r6 := e1, r7 := (.un (.ld .wu 0) (.ld e1)) }, [], [.align8 e1, .valid ⟨(some e1), 0#64⟩ 4]⟩, (eC 0x1034), .fuel, 3, 3⟩
theorem pointers : (symRun {} readCode 0x1028 3) = some pointers.res := by rfl
abbrev transfer.res : Result :=
  let e0 := (bA (eR .x7) (eC 16))
  let e1 := (.ld e0)
  ⟨⟨{ RegFile.init with r10 := e1, r11 := (eC 0x19c) }, [((mA .x6 16), e1), ((mA .x6 8), (.ld (bA (eR .x7) (eC 8)))), ((mA .x6 0), (.ld (eR .x7)))], [.valid (mA .x6 16) 8, .ne (mA .x7 16) (mA .x6 0), .ne (mA .x7 16) (mA .x6 8), .valid (mA .x7 16) 8, .valid (mA .x6 8) 8, .ne (mA .x7 8) (mA .x6 0), .valid (mA .x7 8) 8, .valid (mA .x6 0) 8, .valid (mA .x7 0) 8]⟩, (.ite .geu (eR .x4) (eC 0x19c) (eC 0x1070) (eC 0x1054)), .branch, 8, 8⟩
theorem transfer : (symRun {noAlias := true} moveCode 0x1034 8) = some transfer.res := by rfl
abbrev links.res : Result :=
  let e0 := (bA (eR .x6) (eR .x5))
  let e1 := (bA e0 (eC 32))
  let e2 := (bR (eR .x10) (eC 32))
  ⟨⟨{ RegFile.init with r5 := e1, r10 := e2 }, [((mA .x6 16), (.bin (.st .w 4) (.bin (.st .w 0) (.ld (bA (eR .x6) (eC 16))) e0) e1)), (⟨(some e0), 32#64⟩, (.bin (.st .w 0) (.ld e1) e2)), (⟨(some e0), 0#64⟩, (.bin (.st .w 0) (.ld e0) (eR .x10)))], [.valid (mA .x6 20) 4, .ne (mA .x6 16) ⟨(some e0), 0#64⟩, .ne (mA .x6 16) ⟨(some e0), 32#64⟩, .align8 (eR .x6), .valid (mA .x6 16) 4, .valid ⟨(some e0), 32#64⟩ 4, .align8 e0, .valid ⟨(some e0), 0#64⟩ 4]⟩, (eC 0x1070), .fuel, 7, 7⟩
theorem links : (symRun {noAlias := true} linkCode 0x1054 7) = some links.res := by rfl
abbrev advance.res : Result :=
  let e0 := (bA (eR .x4) (eC 1))
  ⟨⟨{ RegFile.init with r4 := e0, r11 := (eC 0x338) }, [], []⟩, (.ite .ltu e0 (eC 0x338) (eC 0x1028) (eC 0x107c)), .branch, 3, 3⟩
theorem advance : (symRun {} nextCode 0x1070 3) = some advance.res := by rfl

#print axioms seed_at
#print axioms next_at
end Alias29.U2752.Signer.SaveTop
