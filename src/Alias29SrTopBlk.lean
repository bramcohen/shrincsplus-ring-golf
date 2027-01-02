import Alias29SrTop
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrTopBlk

/-! # Tree search, part 6: straight-line blocks (`SrTopBlk.lean`) -/

namespace Alias29.Images.FieldTree.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.FieldTree Alias29.Images.Dp

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n

abbrev kE.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r2 := (.bin .add (.reg .x2) (.c 0xffffffffffffff70#64)), r9 := (.reg .x10), r18 := (.reg .x12), r19 := (.reg .x11) }, [(⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩, (.reg .x10)), (⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩, (.reg .x27)), (⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩, (.reg .x26)), (⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩, (.reg .x25)), (⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩, (.reg .x24)), (⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩, (.reg .x23)), (⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩, (.reg .x22)), (⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩, (.reg .x21)), (⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩, (.reg .x20)), (⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩, (.reg .x19)), (⟨(some (.reg .x2)), 0xffffffffffffff88#64⟩, (.reg .x18)), (⟨(some (.reg .x2)), 0xffffffffffffff80#64⟩, (.reg .x9)), (⟨(some (.reg .x2)), 0xffffffffffffff78#64⟩, (.reg .x8)), (⟨(some (.reg .x2)), 0xffffffffffffff70#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 0xffffffffffffffd8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffd0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffc0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffb0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffffa0#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff98#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff90#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff88#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff80#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff78#64⟩ 8, .valid ⟨(some (.reg .x2)), 0xffffffffffffff70#64⟩ 8]⟩, (.c 0x1048#64), .fuel, 18, 18⟩
theorem kE : (symRun {} (bS 0 18) 0x1000#64 18) = some kE.res := by rfl
abbrev kE2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x110000#64), r6 := (.c 0x130000#64), r20 := (.ld (.reg .x10)), r21 := (.ld (.bin .add (.reg .x10) (.c 8#64))), r22 := (.c 0x110000#64), r23 := (.ld (.bin .add (.reg .x10) (.c 16#64))) }, [], [.valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 8#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1018#64), .fuel, 6, 6⟩
theorem kE2 : (symRun {} (bS 18 6) 0x1000#64 6) = some kE2.res := by rfl
abbrev kZ1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 8#64))
  ⟨⟨{ RegFile.init with r5 := e0 }, [(⟨(some (.reg .x5)), 0#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x5)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x6) (.c 0x1000#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem kZ1 : (symRun {} (bS 24 3) 0x1000#64 9) = some kZ1.res := by rfl
abbrev kZ2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 0x5b8000#64), r6 := (.c 0xdd3000#64) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kZ2 : (symRun {} (bS 27 2) 0x1000#64 2) = some kZ2.res := by rfl
abbrev kZ3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 64#64))
  ⟨⟨{ RegFile.init with r5 := e0 }, [(⟨(some (.reg .x5)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 24#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 16#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 8#64⟩, (.c 0#64)), (⟨(some (.reg .x5)), 0#64⟩, (.c 0#64))], [.valid ⟨(some (.reg .x5)), 56#64⟩ 8, .valid ⟨(some (.reg .x5)), 48#64⟩ 8, .valid ⟨(some (.reg .x5)), 40#64⟩ 8, .valid ⟨(some (.reg .x5)), 32#64⟩ 8, .valid ⟨(some (.reg .x5)), 24#64⟩ 8, .valid ⟨(some (.reg .x5)), 16#64⟩ 8, .valid ⟨(some (.reg .x5)), 8#64⟩ 8, .valid ⟨(some (.reg .x5)), 0#64⟩ 8]⟩, (.ite .ltu e0 (.reg .x6) (.c 0x1000#64) (.c 0x1028#64)), .branch, 10, 10⟩
theorem kZ3 : (symRun {} (bS 29 10) 0x1000#64 19) = some kZ3.res := by rfl
abbrev kL.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 1#64), r24 := (.bin .add (.reg .x22) (.c 32#64)) }, [], []⟩, (.c 0x1024#64), .jump, 3, 3⟩
theorem kL : (symRun {} (bS 39 3) 0x1000#64 3) = some kL.res := by rfl
abbrev kF1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x19)), 120#64⟩, (.reg .x11))], [.valid ⟨(some (.reg .x19)), 120#64⟩ 8]⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem kF1 : (symRun {} (bS 68 1) 0x1000#64 1) = some kF1.res := by rfl
abbrev kF2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 2#64), r27 := (.c 2#64) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kF2 : (symRun {} (bS 69 2) 0x1000#64 2) = some kF2.res := by rfl
abbrev kV.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x8) (.reg .x27) (.c 0x100c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem kV : (symRun {} (bS 71 1) 0x1000#64 9) = some kV.res := by rfl
abbrev kV2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.bin .add (.reg .x9) (.c 64#64)), r27 := (.bin .sll (.reg .x27) (.c 1#64)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kV2 : (symRun {} (bS 72 2) 0x1000#64 2) = some kV2.res := by rfl
abbrev kR.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x22) e0)
  ⟨⟨{ RegFile.init with r5 := e1, r25 := (.ld e1) }, [], [.valid ⟨(some e1), 0#64⟩ 8]⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem kR : (symRun {} (bS 74 3) 0x1000#64 3) = some kR.res := by rfl
abbrev kR2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x17) (.c 0#64) (.c 0x1098#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem kR2 : (symRun {} (bS 78 1) 0x1000#64 9) = some kR2.res := by rfl
abbrev kN.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x20) (.c 1#64))
  let e1 : E := (.bin .add (.reg .x8) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r8 := e1 }, [], []⟩, (.ite .ltu e1 e0 (.c 0xfe0#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem kN : (symRun {} (bS 79 3) 0x1000#64 9) = some kN.res := by rfl
abbrev kP0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 2#64), r27 := (.c 2#64) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kP0 : (symRun {} (bS 83 2) 0x1000#64 2) = some kP0.res := by rfl
abbrev kPV.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x8) (.reg .x27) (.c 0x100c#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem kPV : (symRun {} (bS 85 1) 0x1000#64 9) = some kPV.res := by rfl
abbrev kPV2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r9 := (.bin .add (.reg .x9) (.c 64#64)), r27 := (.bin .sll (.reg .x27) (.c 1#64)) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kPV2 : (symRun {} (bS 86 2) 0x1000#64 2) = some kPV2.res := by rfl
abbrev kP1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 5#64))
  let e1 : E := (.bin .add (.reg .x19) e0)
  let e2 : E := (.bin .add e1 (.c 24#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .sll e3 (.c 1#64))
  let e5 : E := (.bin .add e4 e3)
  let e6 : E := (.bin .sll e5 (.c 3#64))
  let e7 : E := (.bin .add (.reg .x13) e6)
  ⟨⟨{ RegFile.init with r5 := e0, r7 := e3, r14 := (.ld e7), r15 := (.ld (.bin .add e7 (.c 8#64))), r16 := (.ld (.bin .add e7 (.c 16#64))), r28 := e7, r31 := e1 }, [], [.valid ⟨(some e7), 16#64⟩ 8, .valid ⟨(some e7), 8#64⟩ 8, .valid ⟨(some e7), 0#64⟩ 8, .valid ⟨(some e1), 24#64⟩ 8]⟩, (.c 0x1028#64), .fuel, 10, 10⟩
theorem kP1 : (symRun {} (bS 89 10) 0x1000#64 10) = some kP1.res := by rfl
abbrev kP2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x31)), 16#64⟩, (.c 0#64)), (⟨(some (.reg .x31)), 8#64⟩, (.reg .x15)), (⟨(some (.reg .x31)), 0#64⟩, (.reg .x14))], [.valid ⟨(some (.reg .x31)), 16#64⟩ 8, .valid ⟨(some (.reg .x31)), 8#64⟩ 8, .valid ⟨(some (.reg .x31)), 0#64⟩ 8]⟩, (.ite .geu (.reg .x8) (.reg .x20) (.c 0x1030#64) (.c 0x1010#64)), .branch, 4, 4⟩
theorem kP2 : (symRun {} (bS 99 4) 0x1000#64 9) = some kP2.res := by rfl
abbrev kP3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 6#64))
  let e1 : E := (.bin .add (.reg .x19) e0)
  let e2 : E := (.bin .sll (.reg .x16) (.c 32#64))
  let e3 : E := (.bin .srl e2 (.c 48#64))
  ⟨⟨{ RegFile.init with r5 := e1, r6 := e3 }, [(⟨(some e1), 56#64⟩, e3), (⟨(some e1), 24#64⟩, (.bin .srl (.bin .sll (.reg .x16) (.c 48#64)) (.c 48#64)))], [.valid ⟨(some e1), 56#64⟩ 8, .valid ⟨(some e1), 24#64⟩ 8]⟩, (.c 0x1020#64), .fuel, 8, 8⟩
theorem kP3 : (symRun {} (bS 103 8) 0x1000#64 8) = some kP3.res := by rfl
abbrev kPN.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x20) (.c 1#64))
  let e1 : E := (.bin .add (.reg .x8) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r8 := e1 }, [], []⟩, (.ite .ltu e1 e0 (.c 0xf98#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem kPN : (symRun {} (bS 111 3) 0x1000#64 9) = some kPN.res := by rfl
abbrev kPE.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 1#64) }, [], []⟩, (.c 0x13a0#64), .jump, 2, 2⟩
theorem kPE : (symRun {} (bS 114 2) 0x1000#64 2) = some kPE.res := by rfl
abbrev kS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 1#64) }, [], []⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem kS : (symRun {} (bS 117 1) 0x1000#64 1) = some kS.res := by rfl
abbrev kD.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .geu (.reg .x8) (.reg .x20) (.c 0x1010#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem kD : (symRun {} (bS 118 1) 0x1000#64 9) = some kD.res := by rfl
abbrev kD2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.bin .sll (.reg .x8) (.c 1#64)), r9 := (.bin .add (.reg .x9) (.c 64#64)) }, [], []⟩, (.c 0xffc#64), .jump, 3, 3⟩
theorem kD2 : (symRun {} (bS 119 3) 0x1000#64 3) = some kD2.res := by rfl
abbrev kM.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x8) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := e0, r8 := (.bin .add (.reg .x8) (.c 1#64)) }, [], []⟩, (.ite .eq e0 (.c 0#64) (.c 0xd18#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem kM : (symRun {} (bS 304 3) 0x1000#64 9) = some kM.res := by rfl
abbrev kM2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x8) (.c 0xffffffffffffffff#64))
  let e1 : E := (.bin .srl e0 (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r8 := e1, r9 := (.bin .add (.reg .x9) (.c 0xffffffffffffffc0#64)) }, [], []⟩, (.ite .ne e1 (.c 1#64) (.c 0xd58#64) (.c 0x1014#64)), .branch, 5, 5⟩
theorem kM2 : (symRun {} (bS 307 5) 0x1000#64 9) = some kM2.res := by rfl
abbrev kQ0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 1#64))
  let e1 : E := (.bin .sll e0 (.reg .x6))
  let e2 : E := (.bin .add (.reg .x9) (.c 120#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.bin .add e1 e3)
  ⟨⟨{ RegFile.init with r5 := e4, r6 := e3, r27 := (.bin .srl (.bin .sll (.ld e4) (.c 32#64)) (.c 32#64)) }, [], [.valid ⟨(some e4), 0#64⟩ 8, .valid ⟨(some (.reg .x9)), 120#64⟩ 8]⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem kQ0 : (symRun {} (bS 313 7) 0x1000#64 7) = some kQ0.res := by rfl
abbrev kQ1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.c 0#64) }, [], []⟩, (.ite .eq (.reg .x27) (.c 0#64) (.c 0x1068#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem kQ1 : (symRun {} (bS 320 2) 0x1000#64 9) = some kQ1.res := by rfl
abbrev kQ2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.bin .add (.reg .x27) (.c 0xffffffffffffffff#64)), r11 := (.c 0#64) }, [], []⟩, (.c 0x1008#64), .fuel, 2, 2⟩
theorem kQ2 : (symRun {} (bS 322 2) 0x1000#64 2) = some kQ2.res := by rfl
abbrev kQ3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x9) (.c 104#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll (.c 3#64) e1)
  let e3 : E := (.bin .add (.reg .x9) (.c 120#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .add e2 e4)
  let e6 : E := (.ld (.reg .x10))
  let e7 : E := (.bin .add (.reg .x9) (.c 88#64))
  let e8 : E := (.ld e7)
  let e9 : E := (.bin .and e6 e8)
  let e10 : E := (.bin .sll e9 (.c 3#64))
  let e11 : E := (.bin .add e5 e10)
  let e12 : E := (.ld e11)
  let e13 : E := (.bin .sll e12 (.c 32#64))
  let e14 : E := (.bin .srl e13 (.c 32#64))
  ⟨⟨{ RegFile.init with r5 := e14, r6 := e4, r11 := (.bin .add e14 (.c 0xffffffffffffffff#64)), r30 := e10, r31 := e8 }, [], [.valid ⟨(some e11), 0#64⟩ 8, .valid ⟨(some (.reg .x9)), 120#64⟩ 8, .valid ⟨(some (.reg .x9)), 104#64⟩ 8, .valid ⟨(some (.reg .x9)), 88#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x1038#64), .fuel, 14, 14⟩
theorem kQ3 : (symRun {} (bS 325 14) 0x1000#64 14) = some kQ3.res := by rfl
abbrev kQ4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x27) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e0 }, [(⟨(some (.reg .x19)), 88#64⟩, e0), (⟨(some (.reg .x19)), 120#64⟩, (.reg .x11))], [.valid ⟨(some (.reg .x19)), 88#64⟩ 8, .valid ⟨(some (.reg .x19)), 120#64⟩ 8]⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem kQ4 : (symRun {} (bS 339 3) 0x1000#64 3) = some kQ4.res := by rfl
abbrev kQ5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r27 := (.bin .srl (.ld (.bin .add (.reg .x10) (.c 16#64))) (.c 48#64)) }, [], [.valid ⟨(some (.reg .x10)), 16#64⟩ 8]⟩, (.ite .eq (.reg .x5) (.c 0#64) (.c 0xfa8#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem kQ5 : (symRun {} (bS 342 3) 0x1000#64 9) = some kQ5.res := by rfl
abbrev kQ6.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.c 0xbe4#64), .jump, 1, 1⟩
theorem kQ6 : (symRun {} (bS 345 1) 0x1000#64 1) = some kQ6.res := by rfl
abbrev kX.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.ld (.reg .x2)), r2 := (.bin .add (.reg .x2) (.c 144#64)), r8 := (.ld (.bin .add (.reg .x2) (.c 8#64))), r9 := (.ld (.bin .add (.reg .x2) (.c 16#64))), r18 := (.ld (.bin .add (.reg .x2) (.c 24#64))), r19 := (.ld (.bin .add (.reg .x2) (.c 32#64))), r20 := (.ld (.bin .add (.reg .x2) (.c 40#64))), r21 := (.ld (.bin .add (.reg .x2) (.c 48#64))), r22 := (.ld (.bin .add (.reg .x2) (.c 56#64))), r23 := (.ld (.bin .add (.reg .x2) (.c 64#64))), r24 := (.ld (.bin .add (.reg .x2) (.c 72#64))), r25 := (.ld (.bin .add (.reg .x2) (.c 80#64))), r26 := (.ld (.bin .add (.reg .x2) (.c 88#64))), r27 := (.ld (.bin .add (.reg .x2) (.c 96#64))) }, [], [.valid ⟨(some (.reg .x2)), 96#64⟩ 8, .valid ⟨(some (.reg .x2)), 88#64⟩ 8, .valid ⟨(some (.reg .x2)), 80#64⟩ 8, .valid ⟨(some (.reg .x2)), 72#64⟩ 8, .valid ⟨(some (.reg .x2)), 64#64⟩ 8, .valid ⟨(some (.reg .x2)), 56#64⟩ 8, .valid ⟨(some (.reg .x2)), 48#64⟩ 8, .valid ⟨(some (.reg .x2)), 40#64⟩ 8, .valid ⟨(some (.reg .x2)), 32#64⟩ 8, .valid ⟨(some (.reg .x2)), 24#64⟩ 8, .valid ⟨(some (.reg .x2)), 16#64⟩ 8, .valid ⟨(some (.reg .x2)), 8#64⟩ 8, .valid ⟨(some (.reg .x2)), 0#64⟩ 8]⟩, (.c 0x1038#64), .fuel, 14, 14⟩
theorem kX : (symRun {} (bS 346 14) 0x1000#64 14) = some kX.res := by rfl

variable {image : Image} {b : Word}

theorem tE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp image b 18 18 [.x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE rfl (CodeAt.sub hc 0 18 (by decide)) s hpc (by simp only [Result.obligs, kE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kE.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tE2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 18) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 24 [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x130000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE2 rfl (CodeAt.sub hc 18 6 (by decide)) s hpc (by simp only [Result.obligs, kE2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 24) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 24 else 27) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ1 rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp only [Result.obligs, kZ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ1.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tZ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 2 29 [.x5, .x6] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      t.getReg .x6 = 0xdd3000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ2 rfl (CodeAt.sub hc 27 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 29) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) (h2 : Ok (s.getReg .x5 + 16#64)) (h3 : Ok (s.getReg .x5 + 24#64)) (h4 : Ok (s.getReg .x5 + 32#64)) (h5 : Ok (s.getReg .x5 + 40#64)) (h6 : Ok (s.getReg .x5 + 48#64)) (h7 : Ok (s.getReg .x5 + 56#64)) :
    ∃ t, Stp image b 10 (if (s.getReg .x5 + 64#64).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 64#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 56#64 then 0#64 else if a = s.getReg .x5 + 48#64 then 0#64 else if a = s.getReg .x5 + 40#64 then 0#64 else if a = s.getReg .x5 + 32#64 then 0#64 else if a = s.getReg .x5 + 24#64 then 0#64 else if a = s.getReg .x5 + 16#64 then 0#64 else if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ3 rfl (CodeAt.sub hc 29 10 (by decide)) s hpc (by simp only [Result.obligs, kZ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ3.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tL (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kL rfl (CodeAt.sub hc 39 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Word 67 is a detour (`SrGo`); 68 and 69 are also entries of the joint search, as are 83, 117 and 313. -/
theorem tF1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 68) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 69 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF1 rfl (CodeAt.sub hc 68 1 (by decide)) s hpc (by simp only [Result.obligs, kF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kF1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tF2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF2 rfl (CodeAt.sub hc 69 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 71) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 72 else 74) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV rfl (CodeAt.sub hc 71 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 2 74 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV2 rfl (CodeAt.sub hc 72 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 74) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 77 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR rfl (CodeAt.sub hc 74 3 (by decide)) s hpc (by simp only [Result.obligs, kR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 78) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 79 else 116) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR2 rfl (CodeAt.sub hc 78 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 71 else 82) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kN rfl (CodeAt.sub hc 79 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kN.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tP0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 83) :
    ∃ t, Stp image b 2 85 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP0 rfl (CodeAt.sub hc 83 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPV (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 85) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 86 else 88) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV rfl (CodeAt.sub hc 85 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tPV2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 2 88 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV2 rfl (CodeAt.sub hc 86 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3))) (h2 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64)) (h3 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, Stp image b 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP1 rfl (CodeAt.sub hc 89 10 (by decide)) s hpc (by simp only [Result.obligs, kP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 99) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b 4 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP2 rfl (CodeAt.sub hc 99 4 (by decide)) s hpc (by simp only [Result.obligs, kP2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tP3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 103) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, Stp image b 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP3 rfl (CodeAt.sub hc 103 8 (by decide)) s hpc (by simp only [Result.obligs, kP3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPN (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 111) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPN rfl (CodeAt.sub hc 111 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tPE (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPE rfl (CodeAt.sub hc 114 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tS (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 117) :
    ∃ t, Stp image b 1 118 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kS rfl (CodeAt.sub hc 117 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tD (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 118) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 119 else 122) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD rfl (CodeAt.sub hc 118 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tD2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 119) :
    ∃ t, Stp image b 3 118 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD2 rfl (CodeAt.sub hc 119 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tM (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 304) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 118 else 307) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM rfl (CodeAt.sub hc 304 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tM2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 307) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 312 else 137) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM2 rfl (CodeAt.sub hc 307 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM2.res, E.eval]; exact pcF (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ0 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 313) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 7 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ0 rfl (CodeAt.sub hc 313 7 (by decide)) s hpc (by simp only [Result.obligs, kQ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ1 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 320) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 346 else 322) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ1 rfl (CodeAt.sub hc 320 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ1.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ2 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 322) :
    ∃ t, Stp image b 2 324 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ2 rfl (CodeAt.sub hc 322 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ3 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 325) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 339 [.x5, .x6, .x11, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ3 rfl (CodeAt.sub hc 325 14 (by decide)) s hpc (by simp only [Result.obligs, kQ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ4 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 339) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 342 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ4 rfl (CodeAt.sub hc 339 3 (by decide)) s hpc (by simp only [Result.obligs, kQ4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kQ4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ5 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 342) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 (if s.getReg .x5 = 0#64 then 320 else 345) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ5 rfl (CodeAt.sub hc 342 3 (by decide)) s hpc (by simp only [Result.obligs, kQ5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ5.res, E.eval]; exact pcT (by (first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)) rfl rfl

theorem tQ6 (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 345) :
    ∃ t, Stp image b 1 82 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ6 rfl (CodeAt.sub hc 345 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ6.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tX (hc : CodeAt image b CODE_ms_search) (s : MachineState) (hpc : s.pc = ad b 346) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h4 : Ok (s.getReg .x2 + 32#64)) (h5 : Ok (s.getReg .x2 + 40#64)) (h6 : Ok (s.getReg .x2 + 48#64)) (h7 : Ok (s.getReg .x2 + 56#64)) (h8 : Ok (s.getReg .x2 + 64#64)) (h9 : Ok (s.getReg .x2 + 72#64)) (h10 : Ok (s.getReg .x2 + 80#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp image b 14 360 [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kX rfl (CodeAt.sub hc 346 14 (by decide)) s hpc (by simp only [Result.obligs, kX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kX.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end Alias29.Images.FieldTree.Sr.Top

end E1SrTopBlk

