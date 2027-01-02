import SymIrAbbrev2752
import VerifierPosition2752
import Alias29FieldPhysical

/-! Cut the 2,752-byte verifier's `ringDigits` at its twelve indexed LHU
instructions. Straight-line execution computes the read addresses and checks
all the preceding byte stores. The last block falls through to `unpack`. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

def addr (i : ℕ) := 4728#64 + BitVec.ofNat 64 (4*i)
def block (i len : ℕ) := (ringDigits.drop i).take len
abbrev Here := CodeAt image 4728#64 ringDigits

theorem length : ringDigits.length = 282 := by
  have h := lengths
  simp only [List.map_cons, List.cons.injEq] at h
  exact h.2.2.1

theorem part (code : Here) (i len : ℕ) (h : i + len ≤ 282) :
    CodeAt image (addr i) (block i len) := CodeAt.sub code i len (by rw [length]; exact h)

-- Each block ends just before an LHU, except for the final writes.
abbrev first.res : Result :=
  let e0 := (.ld (eC 0x1048))
  let e1 := (bR e0 (eC 14))
  let e2 := (.bin .divu e1 (eC 0x1491))
  let e3 := (.bin .remu e2 (eC 255))
  let e4 := (.ld (eC 0x1040))
  let e5 := (bR e4 (eC 29))
  let e6 := (.bin .sltu (eR .x16) (eC 0x3c0))
  let e7 := (.bin .sltu (eR .x12) (eC 0x138))
  let e8 := (bA e6 e7)
  let e9 := (bS (eC 6) e8)
  let e10 := (bL (eC 0xffffffffffffffff) e9)
  let e11 := (bX e10 (eC 0xffffffffffffffff))
  let e12 := (bN e5 e11)
  let e13 := (.ld (eC 0x1058))
  let e14 := (bN e13 (eC 1))
  let e15 := (bL e14 (eC 45))
  let e16 := (bN e4 (eC 0x1ff))
  ⟨⟨{ RegFile.init with r5 := (eC 0x1000), r6 := (eC 255), r7 := (bA (bL e3 (eC 1)) (eC 0xfe6000)), r14 := e4, r15 := (.bin .divu e2 (eC 255)), r16 := e3, r17 := (eC 0xfe6000), r28 := e12, r29 := e15, r31 := (eC 0x10e0) }, [(⟨none, 0x1108#64⟩, (bO (bO (bO (bR e4 (eC 35)) (bR (bL e0 (eC 50)) (eC 21))) (bL (bN (.ld (eC 0x1050)) (eC 3)) (eC 43))) e15)), (⟨none, 0x1110#64⟩, e12), (⟨none, 0x1118#64⟩, e9), (⟨none, 0x10e0#64⟩, (bO (bO (bO e16 (bL (eR .x16) (eC 9))) (bL (eR .x13) (eC 19))) (bL (eR .x12) (eC 28)))), (⟨none, 0x1100#64⟩, (eR .x12)), (⟨none, 0x10f8#64⟩, (eR .x13)), (⟨none, 0x10f0#64⟩, (eR .x16)), (⟨none, 0x10e8#64⟩, e16)], []⟩, (eC 0x1344), .fuel, 51, 60⟩
theorem first : (symRun { noAlias := true } (block 0 51) (addr 0) 51) = some first.res := by rfl
abbrev second.res : Result :=
  let e0 := (.bin .remu (eR .x15) (eR .x6))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e0 (eC 1)) (eR .x17)), r15 := (.bin .divu (eR .x15) (eR .x6)), r16 := e0, r28 := e4 }, [((mA .x5 0x400), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x400))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x403) 1, .valid (mA .x5 0x402) 1, .valid (mA .x5 0x401) 1, .align8 (eR .x5), .valid (mA .x5 0x400) 1]⟩, (eC 0x1384), .fuel, 15, 21⟩
theorem second : (symRun { noAlias := true } (block 52 15) (addr 52) 15) = some second.res := by rfl
abbrev guard.res : Result :=
  let e0 := (.bin .remu (eR .x15) (eR .x6))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e0 (eC 1)) (eC 0xfe7f18)), r16 := e0, r17 := (eC 0xfe7f18), r28 := e4 }, [((mA .x5 0x400), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x400))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x407) 1, .valid (mA .x5 0x406) 1, .valid (mA .x5 0x405) 1, .align8 (eR .x5), .valid (mA .x5 0x404) 1]⟩, (eC 0x13c8), .fuel, 16, 19⟩
theorem guard : (symRun { noAlias := true } (block 68 16) (addr 68) 16) = some guard.res := by rfl
abbrev wide.res : Result :=
  let e0 := (bA (eR .x5) (eC 80))
  let e1 := (.ld e0)
  let e2 := (bR e1 (eC 2))
  let e3 := (.ld (eC 0xfe8200))
  let e4 := (.bin .remu e2 e3)
  let e5 := (bA (eR .x5) (eC 88))
  let e6 := (.ld e5)
  let e7 := (bR e6 (eC 1))
  let e8 := (.bin .remu e7 e3)
  let e9 := (bM e8 e3)
  let e10 := (bA e4 e9)
  let e11 := (bL e10 (eC 16))
  let e12 := (bR e11 (eC 16))
  let e13 := (.bin .mulhu e8 e3)
  let e14 := (.bin .sltu e10 e9)
  let e15 := (bA e13 e14)
  let e16 := (bL e15 (eC 16))
  let e17 := (bR e10 (eC 48))
  let e18 := (bO e16 e17)
  let e19 := (.bin .remu e18 (eC 0x5a5))
  let e20 := (bL e19 (eC 48))
  let e21 := (bO e12 e20)
  let e22 := (.bin .remu e21 (eC 0x5a5))
  let e23 := (bR (eR .x7) (eC 4))
  let e24 := (bR e23 (eC 4))
  let e25 := (bN e24 (eC 31))
  ⟨⟨{ RegFile.init with r6 := (eC 0x5a5), r7 := (bA (bL e22 (eC 1)) (eC 0xfe63fc)), r14 := (.bin .divu e21 (eC 0x5a5)), r15 := e22, r16 := (.bin .divu e18 (eC 0x5a5)), r17 := (eC 0xfe63fc), r28 := e25 }, [((mA .x5 0x428), (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x428))) (bN (eR .x7) (eC 15))) (bN e23 (eC 15))) e25))], [.ne ⟨none, 0xfe8200#64⟩ (mA .x5 0x428), .valid (mA .x5 88) 8, .valid (mA .x5 80) 8, .valid (mA .x5 0x42e) 1, .valid (mA .x5 0x42d) 1, .align8 (eR .x5), .valid (mA .x5 0x42c) 1]⟩, (eC 0x1464), .fuel, 38, 62⟩
theorem wide : (symRun { noAlias := true } (block 85 38) (addr 85) 38) = some wide.res := by rfl
abbrev mid1.res : Result :=
  let e0 := (.bin .remu (eR .x16) (eR .x6))
  let e1 := (bL e0 (eC 48))
  let e2 := (bO (eR .x14) e1)
  let e3 := (.bin .remu e2 (eR .x6))
  let e4 := (bR (eR .x7) (eC 4))
  let e5 := (bR e4 (eC 4))
  let e6 := (bR e5 (eC 4))
  let e7 := (bN e6 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e3 (eC 1)) (eR .x17)), r14 := (.bin .divu e2 (eR .x6)), r15 := e3, r16 := (.bin .divu (eR .x16) (eR .x6)), r28 := e7 }, [((mA .x5 0x408), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x408))) (bN (eR .x7) (eC 15))) (bN e4 (eC 15))) (bN e5 (eC 15))) e7))], [.valid (mA .x5 0x40b) 1, .valid (mA .x5 0x40a) 1, .valid (mA .x5 0x409) 1, .align8 (eR .x5), .valid (mA .x5 0x408) 1]⟩, (eC 0x14b4), .fuel, 19, 31⟩
theorem mid1 : (symRun { noAlias := true } (block 124 19) (addr 124) 19) = some mid1.res := by rfl
abbrev mid2.res : Result :=
  let e0 := (.bin .remu (eR .x16) (eR .x6))
  let e1 := (bL e0 (eC 48))
  let e2 := (bO (eR .x14) e1)
  let e3 := (.bin .remu e2 (eR .x6))
  let e4 := (bR (eR .x7) (eC 4))
  let e5 := (bR e4 (eC 4))
  let e6 := (bR e5 (eC 4))
  let e7 := (bN e6 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e3 (eC 1)) (eR .x17)), r14 := (.bin .divu e2 (eR .x6)), r15 := e3, r16 := (.bin .divu (eR .x16) (eR .x6)), r28 := e7 }, [((mA .x5 0x408), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x408))) (bN (eR .x7) (eC 15))) (bN e4 (eC 15))) (bN e5 (eC 15))) e7))], [.valid (mA .x5 0x40f) 1, .valid (mA .x5 0x40e) 1, .valid (mA .x5 0x40d) 1, .align8 (eR .x5), .valid (mA .x5 0x40c) 1]⟩, (eC 0x1504), .fuel, 19, 31⟩
theorem mid2 : (symRun { noAlias := true } (block 144 19) (addr 144) 19) = some mid2.res := by rfl
abbrev mid3.res : Result :=
  let e0 := (.bin .remu (eR .x16) (eR .x6))
  let e1 := (bL e0 (eC 48))
  let e2 := (bO (eR .x14) e1)
  let e3 := (.bin .remu e2 (eR .x6))
  let e4 := (bR (eR .x7) (eC 4))
  let e5 := (bR e4 (eC 4))
  let e6 := (bR e5 (eC 4))
  let e7 := (bN e6 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e3 (eC 1)) (eR .x17)), r14 := (.bin .divu e2 (eR .x6)), r15 := e3, r16 := (.bin .divu (eR .x16) (eR .x6)), r28 := e7 }, [((mA .x5 0x410), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x410))) (bN (eR .x7) (eC 15))) (bN e4 (eC 15))) (bN e5 (eC 15))) e7))], [.valid (mA .x5 0x413) 1, .valid (mA .x5 0x412) 1, .valid (mA .x5 0x411) 1, .align8 (eR .x5), .valid (mA .x5 0x410) 1]⟩, (eC 0x1554), .fuel, 19, 31⟩
theorem mid3 : (symRun { noAlias := true } (block 164 19) (addr 164) 19) = some mid3.res := by rfl
abbrev mid4.res : Result :=
  let e0 := (.bin .remu (eR .x16) (eR .x6))
  let e1 := (bL e0 (eC 48))
  let e2 := (bO (eR .x14) e1)
  let e3 := (.bin .remu e2 (eR .x6))
  let e4 := (bR (eR .x7) (eC 4))
  let e5 := (bR e4 (eC 4))
  let e6 := (bR e5 (eC 4))
  let e7 := (bN e6 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e3 (eC 1)) (eR .x17)), r14 := (.bin .divu e2 (eR .x6)), r15 := e3, r16 := (.bin .divu (eR .x16) (eR .x6)), r28 := e7 }, [((mA .x5 0x410), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x410))) (bN (eR .x7) (eC 15))) (bN e4 (eC 15))) (bN e5 (eC 15))) e7))], [.valid (mA .x5 0x417) 1, .valid (mA .x5 0x416) 1, .valid (mA .x5 0x415) 1, .align8 (eR .x5), .valid (mA .x5 0x414) 1]⟩, (eC 0x15a4), .fuel, 19, 31⟩
theorem mid4 : (symRun { noAlias := true } (block 184 19) (addr 184) 19) = some mid4.res := by rfl
abbrev mid5.res : Result :=
  let e0 := (.bin .remu (eR .x14) (eR .x6))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e0 (eC 1)) (eR .x17)), r14 := (.bin .divu (eR .x14) (eR .x6)), r15 := e0, r28 := e4 }, [((mA .x5 0x418), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x418))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x41b) 1, .valid (mA .x5 0x41a) 1, .valid (mA .x5 0x419) 1, .align8 (eR .x5), .valid (mA .x5 0x418) 1]⟩, (eC 0x15e4), .fuel, 15, 21⟩
theorem mid5 : (symRun { noAlias := true } (block 204 15) (addr 204) 15) = some mid5.res := by rfl
abbrev last0.res : Result :=
  let e0 := (.bin .remu (eR .x14) (eC 0x7e9))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r6 := (eC 0x7e9), r7 := (bA (bL e0 (eC 1)) (eC 0xfe6f46)), r14 := (.bin .divu (eR .x14) (eC 0x7e9)), r15 := e0, r17 := (eC 0xfe6f46), r28 := e4 }, [((mA .x5 0x418), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x418))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x41f) 1, .valid (mA .x5 0x41e) 1, .valid (mA .x5 0x41d) 1, .align8 (eR .x5), .valid (mA .x5 0x41c) 1]⟩, (eC 0x1630), .fuel, 18, 24⟩
theorem last0 : (symRun { noAlias := true } (block 220 18) (addr 220) 18) = some last0.res := by rfl
abbrev last1.res : Result :=
  let e0 := (.bin .remu (eR .x14) (eR .x6))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e0 (eC 1)) (eR .x17)), r14 := (.bin .divu (eR .x14) (eR .x6)), r15 := e0, r28 := e4 }, [((mA .x5 0x420), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x420))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x423) 1, .valid (mA .x5 0x422) 1, .valid (mA .x5 0x421) 1, .align8 (eR .x5), .valid (mA .x5 0x420) 1]⟩, (eC 0x1670), .fuel, 15, 21⟩
theorem last1 : (symRun { noAlias := true } (block 239 15) (addr 239) 15) = some last1.res := by rfl
abbrev last2.res : Result :=
  let e0 := (.bin .remu (eR .x14) (eR .x6))
  let e1 := (bR (eR .x7) (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bR e2 (eC 4))
  let e4 := (bN e3 (eC 15))
  ⟨⟨{ RegFile.init with r7 := (bA (bL e0 (eC 1)) (eR .x17)), r14 := (.bin .divu (eR .x14) (eR .x6)), r15 := e0, r28 := e4 }, [((mA .x5 0x420), (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (bA (eR .x5) (eC 0x420))) (bN (eR .x7) (eC 15))) (bN e1 (eC 15))) (bN e2 (eC 15))) e4))], [.valid (mA .x5 0x427) 1, .valid (mA .x5 0x426) 1, .valid (mA .x5 0x425) 1, .align8 (eR .x5), .valid (mA .x5 0x424) 1]⟩, (eC 0x16b0), .fuel, 15, 21⟩
theorem last2 : (symRun { noAlias := true } (block 255 15) (addr 255) 15) = some last2.res := by rfl
abbrev finish.res : Result :=
  let e0 := (bR (eR .x7) (eC 4))
  let e1 := (bR e0 (eC 4))
  let e2 := (bR e1 (eC 4))
  let e3 := (bN e2 (eC 15))
  ⟨⟨{ RegFile.init with r7 := e2, r28 := e3 }, [((mA .x5 0x428), (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (bA (eR .x5) (eC 0x428))) (bN (eR .x7) (eC 15))) (bN e0 (eC 15))) (bN e1 (eC 15))) e3))], [.valid (mA .x5 0x42b) 1, .valid (mA .x5 0x42a) 1, .valid (mA .x5 0x429) 1, .align8 (eR .x5), .valid (mA .x5 0x428) 1]⟩, (eC 0x16e0), .fuel, 11, 11⟩
theorem finish : (symRun { noAlias := true } (block 271 11) (addr 271) 11) = some finish.res := by rfl

#print axioms length
#print axioms part
#print axioms first
#print axioms second
#print axioms guard
#print axioms wide
#print axioms mid1
#print axioms mid2
#print axioms mid3
#print axioms mid4
#print axioms mid5
#print axioms last0
#print axioms last1
#print axioms last2
#print axioms finish
end Alias29.U2752.Verifier.RingDigits
