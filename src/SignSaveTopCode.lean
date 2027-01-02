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

abbrev seed.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r3 := (.c 0x50000#64), r4 := (.c 2#64) }, [(⟨none, 0x50060#64⟩, (.bin (.st .w 0) (.ld (.c 0x50060#64)) (.reg .x18))), (⟨none, 0x50040#64⟩, (.bin (.st .w 0) (.ld (.c 0x50040#64)) (.reg .x17)))], []⟩, (.c 0x1028#64), .fuel, 4, 4⟩
theorem seed : (symRun {} seedCode 0x1018 4) = some seed.res := by rfl
abbrev pointers.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x4) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x3) e0)
  ⟨⟨{ RegFile.init with r5 := e0, r6 := e1, r7 := (.un (.ld .wu 0) (.ld e1)) }, [], [.align8 e1, .valid ⟨(some e1), 0#64⟩ 4]⟩, (.c 0x1034#64), .fuel, 3, 3⟩
theorem pointers : (symRun {} readCode 0x1028 3) = some pointers.res := by rfl
abbrev transfer.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x7) (.c 16#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r10 := e1, r11 := (.c 0x19c#64) }, [(⟨(some (.reg .x6)), 16#64⟩, e1), (⟨(some (.reg .x6)), 8#64⟩, (.ld (.bin .add (.reg .x7) (.c 8#64)))), (⟨(some (.reg .x6)), 0#64⟩, (.ld (.reg .x7)))], [.valid ⟨(some (.reg .x6)), 16#64⟩ 8, .ne ⟨(some (.reg .x7)), 16#64⟩ ⟨(some (.reg .x6)), 0#64⟩, .ne ⟨(some (.reg .x7)), 16#64⟩ ⟨(some (.reg .x6)), 8#64⟩, .valid ⟨(some (.reg .x7)), 16#64⟩ 8, .valid ⟨(some (.reg .x6)), 8#64⟩ 8, .ne ⟨(some (.reg .x7)), 8#64⟩ ⟨(some (.reg .x6)), 0#64⟩, .valid ⟨(some (.reg .x7)), 8#64⟩ 8, .valid ⟨(some (.reg .x6)), 0#64⟩ 8, .valid ⟨(some (.reg .x7)), 0#64⟩ 8]⟩, (.ite .geu (.reg .x4) (.c 0x19c#64) (.c 0x1070#64) (.c 0x1054#64)), .branch, 8, 8⟩
theorem transfer : (symRun {noAlias := true} moveCode 0x1034 8) = some transfer.res := by rfl
abbrev links.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.reg .x5))
  let e1 : E := (.bin .add e0 (.c 32#64))
  let e2 : E := (.bin .srl (.reg .x10) (.c 32#64))
  ⟨⟨{ RegFile.init with r5 := e1, r10 := e2 }, [(⟨(some (.reg .x6)), 16#64⟩, (.bin (.st .w 4) (.bin (.st .w 0) (.ld (.bin .add (.reg .x6) (.c 16#64))) e0) e1)), (⟨(some e0), 32#64⟩, (.bin (.st .w 0) (.ld e1) e2)), (⟨(some e0), 0#64⟩, (.bin (.st .w 0) (.ld e0) (.reg .x10)))], [.valid ⟨(some (.reg .x6)), 20#64⟩ 4, .ne ⟨(some (.reg .x6)), 16#64⟩ ⟨(some e0), 0#64⟩, .ne ⟨(some (.reg .x6)), 16#64⟩ ⟨(some e0), 32#64⟩, .align8 (.reg .x6), .valid ⟨(some (.reg .x6)), 16#64⟩ 4, .valid ⟨(some e0), 32#64⟩ 4, .align8 e0, .valid ⟨(some e0), 0#64⟩ 4]⟩, (.c 0x1070#64), .fuel, 7, 7⟩
theorem links : (symRun {noAlias := true} linkCode 0x1054 7) = some links.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 1#64))
  ⟨⟨{ RegFile.init with r4 := e0, r11 := (.c 0x338#64) }, [], []⟩, (.ite .ltu e0 (.c 0x338#64) (.c 0x1028#64) (.c 0x107c#64)), .branch, 3, 3⟩
theorem advance : (symRun {} nextCode 0x1070 3) = some advance.res := by rfl

#print axioms seed_at
#print axioms next_at
end Alias29.U2752.Signer.SaveTop
