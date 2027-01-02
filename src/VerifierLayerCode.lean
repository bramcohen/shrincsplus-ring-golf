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

abbrev init.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r4 := (.c 0xfe8700#64), r23 := (.c 0#64) }, [], []⟩, (.c 0x1ffc#64), .fuel, 3, 3⟩
theorem init : (symRun {} (part 0 3) 8176 3) = some init.res := by rfl
abbrev request.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x23) (.c 3#64))
  let e1 : E := (.bin .add e0 (.c 0x10e8#64))
  let e2 : E := (.ld e1)
  let e3 : E := (.bin .sll e2 (.c 12#64))
  let e4 : E := (.ld (.c 0x10e0#64))
  let e5 : E := (.bin .add (.reg .x4) (.c 72#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .srl e4 e6)
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := e3, r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r26 := e2, r27 := e7 }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.reg .x16)), (⟨none, 0x1020#64⟩, (.reg .x15)), (⟨none, 0x1018#64⟩, (.reg .x13)), (⟨none, 0x1010#64⟩, (.reg .x12)), (⟨none, 0x1008#64⟩, e7), (⟨none, 0x1000#64⟩, (.bin .add (.bin .or (.bin .sll (.reg .x23) (.c 8#64)) e3) (.c 4#64))), (⟨none, 0x1130#64⟩, (.reg .x24))], [.ne ⟨(some e0), 0x10e8#64⟩ ⟨none, 0x1130#64⟩, .valid ⟨(some e0), 0x10e8#64⟩ 8, .ne ⟨(some (.reg .x4)), 72#64⟩ ⟨none, 0x1130#64⟩, .valid ⟨(some (.reg .x4)), 72#64⟩ 8]⟩, (.c 0x2058#64), .ecall, 23, 23⟩
theorem request : (symRun { noAlias := true } (part 3 24) 8188 24) = some request.res := by rfl
abbrev loadRow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x4)), r14 := (.ld (.bin .add (.reg .x4) (.c 8#64))), r30 := (.ld (.bin .add (.reg .x4) (.c 16#64))) }, [], [.valid ⟨(some (.reg .x4)), 16#64⟩ 8, .valid ⟨(some (.reg .x4)), 8#64⟩ 8, .valid ⟨(some (.reg .x4)), 0#64⟩ 8]⟩, (.c 0x2068#64), .fuel, 3, 3⟩
theorem loadRow : (symRun {} (part 27 3) 8284 3) = some loadRow.res := by rfl
abbrev threshold.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 24#64))
  let e1 : E := (.ld e0)
  ⟨⟨{ RegFile.init with r7 := e1 }, [], [.valid ⟨(some (.reg .x4)), 24#64⟩ 8]⟩, (.ite .ltu (.reg .x29) e1 (.c 0x20e4#64) (.c 0x20d8#64)), .branch, 2, 2⟩
theorem threshold : (symRun {} (part 56 2) 8400 2) = some threshold.res := by rfl
abbrev fail.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r5 := (.c 1#64), r10 := (.c 1#64) }, [], []⟩, (.c 0x20e0#64), .ecall, 2, 2⟩
theorem fail : (symRun {} (part 58 3) 8408 3) = some fail.res := by rfl

theorem arithmetic : CodeAt image 8296 DrawArithmetic.code :=
  partAt 30 26 (by decide)

#print axioms partAt
#print axioms request
#print axioms arithmetic
end Alias29.U2752.Verifier.LayerDraw
