import SymIrAbbrev2752
import VerifierImage2752

/-! Locate the verifier's shared draw routine and the HT0 setup.
All four layers execute the same instructions after PC 8188. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

private theorem here : CodeAt image 8176 layers := by
  have sizes := lengths
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at sizes
  rcases sizes with ⟨a,b,c,d,e,f,g,_⟩
  apply CodeAt.of_append
    (pre := entry ++ position ++ ringDigits ++ unpack ++ ring ++ owner)
    (post := top ++ compareKey)
  · simp only [image, code, List.append_assoc]
  · simp only [List.length_append, a,b,c,d,e,f]
    rfl
  · simp only [List.length_append, a,b,c,d,e,f,g]
    decide

def part (off len : Nat) := (layers.drop off).take len

theorem partAt (off len : Nat) (bound : off + len ≤ 956) :
    CodeAt image (8176#64 + BitVec.ofNat 64 (4*off)) (part off len) :=
  CodeAt.sub here off len (by rw [show layers.length = 956 by decide +kernel]; exact bound)

abbrev init.res : Result :=
  ⟨⟨{ RegFile.init with r4 := (eC 0xfe8700), r23 := (eC 0) }, [], []⟩, (eC 0x1ffc), .fuel, 3, 3⟩
theorem init : (symRun {} (part 0 3) 8176 3) = some init.res := by rfl
abbrev request.res : Result :=
  let e0 := (bL (eR .x23) (eC 3))
  let e1 := (bA e0 (eC 0x10e8))
  let e2 := (.ld e1)
  let e3 := (bL e2 (eC 12))
  let e4 := (.ld (eC 0x10e0))
  let e5 := (bA (eR .x4) (eC 72))
  let e6 := (.ld e5)
  let e7 := (bR e4 e6)
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := e3, r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040), r26 := e2, r27 := e7 }, [(⟨none, 0x1038#64⟩, (eC 0)), (⟨none, 0x1030#64⟩, (eC 0)), (⟨none, 0x1028#64⟩, (eR .x16)), (⟨none, 0x1020#64⟩, (eR .x15)), (⟨none, 0x1018#64⟩, (eR .x13)), (⟨none, 0x1010#64⟩, (eR .x12)), (⟨none, 0x1008#64⟩, e7), (⟨none, 0x1000#64⟩, (bA (bO (bL (eR .x23) (eC 8)) e3) (eC 4))), (⟨none, 0x1130#64⟩, (eR .x24))], [.ne ⟨(some e0), 0x10e8#64⟩ ⟨none, 0x1130#64⟩, .valid ⟨(some e0), 0x10e8#64⟩ 8, .ne (mA .x4 72) ⟨none, 0x1130#64⟩, .valid (mA .x4 72) 8]⟩, (eC 0x2058), .ecall, 23, 23⟩
theorem request : (symRun { noAlias := true } (part 3 24) 8188 24) = some request.res := by rfl
abbrev loadRow.res : Result :=
  ⟨⟨{ RegFile.init with r13 := (.ld (eR .x4)), r14 := (.ld (bA (eR .x4) (eC 8))), r30 := (.ld (bA (eR .x4) (eC 16))) }, [], [.valid (mA .x4 16) 8, .valid (mA .x4 8) 8, .valid (mA .x4 0) 8]⟩, (eC 0x2068), .fuel, 3, 3⟩
theorem loadRow : (symRun {} (part 27 3) 8284 3) = some loadRow.res := by rfl
abbrev threshold.res : Result :=
  let e0 := (bA (eR .x4) (eC 24))
  let e1 := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := e1 }, [], [.valid (mA .x4 24) 8]⟩, (.ite .ltu (eR .x29) e1 (eC 0x20e4) (eC 0x20d8)), .branch, 2, 2⟩
theorem threshold : (symRun {} (part 56 2) 8400 2) = some threshold.res := by rfl
abbrev fail.res : Result :=
  ⟨⟨{ RegFile.init with r5 := (eC 1), r10 := (eC 1) }, [], []⟩, (eC 0x20e0), .ecall, 2, 2⟩
theorem fail : (symRun {} (part 58 3) 8408 3) = some fail.res := by rfl

theorem arithmetic : CodeAt image 8296 DrawArithmetic.code :=
  partAt 30 26 (by decide)

#print axioms partAt
#print axioms request
#print axioms arithmetic
end Alias29.U2752.Verifier.LayerDraw
