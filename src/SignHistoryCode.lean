import SignGateCode

/-! The two history tests after a successful coordinates call.
Split out the unaligned byte reads from the address calculations. -/
namespace Alias29.U2752.Signer.Scan.Bitmap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.Digest
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def rowCode : List (BitVec 32) := [0x00058937, 0x00c90933]
def pairCode : List (BitVec 32) :=
  [0x000599b7, 0x00661313, 0x006989b3, 0x0036d313,
   0x006989b3, 0x0076f313, 0x00100a13, 0x006a1a33]

private def code := rowCode ++ [0x00094303, 0xe80318e3] ++ pairCode ++
  [0x0009c303, 0x01437333, 0xe60312e3]

private theorem code_at : CodeAt image 0x1384 code := by
  exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem row_at : CodeAt image 0x1384 rowCode := CodeAt.sub code_at 0 2 (by decide)
theorem row_load : CodeAt image 0x138c [0x00094303] := CodeAt.sub code_at 2 1 (by decide)
theorem row_branch : CodeAt image 0x1390 [0xe80318e3] := CodeAt.sub code_at 3 1 (by decide)
theorem pair_at : CodeAt image 0x1394 pairCode := CodeAt.sub code_at 4 8 (by decide)
theorem pair_load : CodeAt image 0x13b4 [0x0009c303] := CodeAt.sub code_at 12 1 (by decide)
theorem pair_branch : CodeAt image 0x13b8 [0x01437333, 0xe60312e3] :=
  CodeAt.sub code_at 13 2 (by decide)

abbrev rowSetup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r18 := (.bin .add (.reg .x12) (.c 0x58000#64)) }, [], []⟩, (.c 0x138c#64), .fuel, 2, 2⟩
theorem rowSetup : (symRun {} rowCode 0x1384 2) = some rowSetup.res := by rfl
abbrev rowTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x6) (.c 0#64) (.c 0x1220#64) (.c 0x1394#64)), .branch, 1, 1⟩
theorem rowTest : (symRun {} [0xe80318e3] 0x1390 1) = some rowTest.res := by rfl
abbrev pairSetup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x13) (.c 7#64))
  ⟨⟨{ RegFile.init with r6 := e0, r19 := (.bin .add (.bin .add (.bin .sll (.reg .x12) (.c 6#64)) (.c 0x59000#64)) (.bin .srl (.reg .x13) (.c 3#64))), r20 := (.bin .sll (.c 1#64) e0) }, [], []⟩, (.c 0x13b4#64), .fuel, 8, 8⟩
theorem pairSetup : (symRun {} pairCode 0x1394 8) = some pairSetup.res := by rfl
abbrev pairTest.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .and (.reg .x6) (.reg .x20))
  ⟨⟨{ RegFile.init with r6 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x1220#64) (.c 0x13c0#64)), .branch, 2, 2⟩
theorem pairTest : (symRun {} [0x01437333, 0xe60312e3] 0x13b8 2) = some pairTest.res := by rfl

#print axioms row_at
#print axioms pair_branch
end Alias29.U2752.Signer.Scan.Bitmap
