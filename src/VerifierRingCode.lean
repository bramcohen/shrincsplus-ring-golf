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
abbrev first.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x1048#64))
  let e1 : E := (.bin .srl e0 (.c 14#64))
  let e2 : E := (.bin .divu e1 (.c 0x1491#64))
  let e3 : E := (.bin .remu e2 (.c 255#64))
  let e4 : E := (.ld (.c 0x1040#64))
  let e5 : E := (.bin .srl e4 (.c 29#64))
  let e6 : E := (.bin .sltu (.reg .x16) (.c 0x3c0#64))
  let e7 : E := (.bin .sltu (.reg .x12) (.c 0x138#64))
  let e8 : E := (.bin .add e6 e7)
  let e9 : E := (.bin .sub (.c 6#64) e8)
  let e10 : E := (.bin .sll (.c 0xffffffffffffffff#64) e9)
  let e11 : E := (.bin .xor e10 (.c 0xffffffffffffffff#64))
  let e12 : E := (.bin .and e5 e11)
  let e13 : E := (.ld (.c 0x1058#64))
  let e14 : E := (.bin .and e13 (.c 1#64))
  let e15 : E := (.bin .sll e14 (.c 45#64))
  let e16 : E := (.bin .and e4 (.c 0x1ff#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0x1000#64), r6 := (.c 255#64), r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.c 0xfe6000#64)), r14 := e4, r15 := (.bin .divu e2 (.c 255#64)), r16 := e3, r17 := (.c 0xfe6000#64), r28 := e12, r29 := e15, r31 := (.c 0x10e0#64) }, [(⟨none, 0x1108#64⟩, (.bin .or (.bin .or (.bin .or (.bin .srl e4 (.c 35#64)) (.bin .srl (.bin .sll e0 (.c 50#64)) (.c 21#64))) (.bin .sll (.bin .and (.ld (.c 0x1050#64)) (.c 3#64)) (.c 43#64))) e15)), (⟨none, 0x1110#64⟩, e12), (⟨none, 0x1118#64⟩, e9), (⟨none, 0x10e0#64⟩, (.bin .or (.bin .or (.bin .or e16 (.bin .sll (.reg .x16) (.c 9#64))) (.bin .sll (.reg .x13) (.c 19#64))) (.bin .sll (.reg .x12) (.c 28#64)))), (⟨none, 0x1100#64⟩, (.reg .x12)), (⟨none, 0x10f8#64⟩, (.reg .x13)), (⟨none, 0x10f0#64⟩, (.reg .x16)), (⟨none, 0x10e8#64⟩, e16)], []⟩, (.c 0x1344#64), .fuel, 51, 60⟩
theorem first : (symRun { noAlias := true } (block 0 51) (addr 0) 51) = some first.res := by rfl
abbrev second.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x15) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r15 := (.bin .divu (.reg .x15) (.reg .x6)), r16 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x400#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x400#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x403#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x402#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x401#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x400#64⟩ 1]⟩, (.c 0x1384#64), .fuel, 15, 21⟩
theorem second : (symRun { noAlias := true } (block 52 15) (addr 52) 15) = some second.res := by rfl
abbrev guard.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x15) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.c 0xfe7f18#64)), r16 := e0, r17 := (.c 0xfe7f18#64), r28 := e4 }, [(⟨(some (.reg .x5)), 0x400#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x400#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x407#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x406#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x405#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x404#64⟩ 1]⟩, (.c 0x13c8#64), .fuel, 16, 19⟩
theorem guard : (symRun { noAlias := true } (block 68 16) (addr 68) 16) = some guard.res := by rfl
abbrev wide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x5) (.c 80#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .srl e1 (.c 2#64))
  let e3 : E := (.ld (.c 0xfe8200#64))
  let e4 : E := (.bin .remu e2 e3)
  let e5 : E := (.bin .add (.reg .x5) (.c 88#64))
  let e6 : E := (.ld e5)
  let e7 : E := (.bin .srl e6 (.c 1#64))
  let e8 : E := (.bin .remu e7 e3)
  let e9 : E := (.bin .mul e8 e3)
  let e10 : E := (.bin .add e4 e9)
  let e11 : E := (.bin .sll e10 (.c 16#64))
  let e12 : E := (.bin .srl e11 (.c 16#64))
  let e13 : E := (.bin .mulhu e8 e3)
  let e14 : E := (.bin .sltu e10 e9)
  let e15 : E := (.bin .add e13 e14)
  let e16 : E := (.bin .sll e15 (.c 16#64))
  let e17 : E := (.bin .srl e10 (.c 48#64))
  let e18 : E := (.bin .or e16 e17)
  let e19 : E := (.bin .remu e18 (.c 0x5a5#64))
  let e20 : E := (.bin .sll e19 (.c 48#64))
  let e21 : E := (.bin .or e12 e20)
  let e22 : E := (.bin .remu e21 (.c 0x5a5#64))
  let e23 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e24 : E := (.bin .srl e23 (.c 4#64))
  let e25 : E := (.bin .and e24 (.c 31#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x5a5#64), r7 := (.bin .add (.bin .sll e22 (.c 1#64)) (.c 0xfe63fc#64)), r14 := (.bin .divu e21 (.c 0x5a5#64)), r15 := e22, r16 := (.bin .divu e18 (.c 0x5a5#64)), r17 := (.c 0xfe63fc#64), r28 := e25 }, [(⟨(some (.reg .x5)), 0x428#64⟩, (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x428#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e23 (.c 15#64))) e25))], [.ne ⟨none, 0xfe8200#64⟩ ⟨(some (.reg .x5)), 0x428#64⟩, .valid ⟨(some (.reg .x5)), 88#64⟩ 8, .valid ⟨(some (.reg .x5)), 80#64⟩ 8, .valid ⟨(some (.reg .x5)), 0x42e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x42d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x42c#64⟩ 1]⟩, (.c 0x1464#64), .fuel, 38, 62⟩
theorem wide : (symRun { noAlias := true } (block 85 38) (addr 85) 38) = some wide.res := by rfl
abbrev mid1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x408#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x408#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x40b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x409#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x408#64⟩ 1]⟩, (.c 0x14b4#64), .fuel, 19, 31⟩
theorem mid1 : (symRun { noAlias := true } (block 124 19) (addr 124) 19) = some mid1.res := by rfl
abbrev mid2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x408#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x408#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x40f#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x40d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x40c#64⟩ 1]⟩, (.c 0x1504#64), .fuel, 19, 31⟩
theorem mid2 : (symRun { noAlias := true } (block 144 19) (addr 144) 19) = some mid2.res := by rfl
abbrev mid3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x410#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x410#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x413#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x412#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x411#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x410#64⟩ 1]⟩, (.c 0x1554#64), .fuel, 19, 31⟩
theorem mid3 : (symRun { noAlias := true } (block 164 19) (addr 164) 19) = some mid3.res := by rfl
abbrev mid4.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x16) (.reg .x6))
  let e1 : E := (.bin .sll e0 (.c 48#64))
  let e2 : E := (.bin .or (.reg .x14) e1)
  let e3 : E := (.bin .remu e2 (.reg .x6))
  let e4 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e5 : E := (.bin .srl e4 (.c 4#64))
  let e6 : E := (.bin .srl e5 (.c 4#64))
  let e7 : E := (.bin .and e6 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e3 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu e2 (.reg .x6)), r15 := e3, r16 := (.bin .divu (.reg .x16) (.reg .x6)), r28 := e7 }, [(⟨(some (.reg .x5)), 0x410#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x410#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e4 (.c 15#64))) (.bin .and e5 (.c 15#64))) e7))], [.valid ⟨(some (.reg .x5)), 0x417#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x416#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x415#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x414#64⟩ 1]⟩, (.c 0x15a4#64), .fuel, 19, 31⟩
theorem mid4 : (symRun { noAlias := true } (block 184 19) (addr 184) 19) = some mid4.res := by rfl
abbrev mid5.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x418#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x418#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x41b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x419#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x418#64⟩ 1]⟩, (.c 0x15e4#64), .fuel, 15, 21⟩
theorem mid5 : (symRun { noAlias := true } (block 204 15) (addr 204) 15) = some mid5.res := by rfl
abbrev last0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.c 0x7e9#64))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x7e9#64), r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.c 0xfe6f46#64)), r14 := (.bin .divu (.reg .x14) (.c 0x7e9#64)), r15 := e0, r17 := (.c 0xfe6f46#64), r28 := e4 }, [(⟨(some (.reg .x5)), 0x418#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x418#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x41f#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41e#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x41d#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x41c#64⟩ 1]⟩, (.c 0x1630#64), .fuel, 18, 24⟩
theorem last0 : (symRun { noAlias := true } (block 220 18) (addr 220) 18) = some last0.res := by rfl
abbrev last1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x420#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x420#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x423#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x422#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x421#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x420#64⟩ 1]⟩, (.c 0x1670#64), .fuel, 15, 21⟩
theorem last1 : (symRun { noAlias := true } (block 239 15) (addr 239) 15) = some last1.res := by rfl
abbrev last2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x14) (.reg .x6))
  let e1 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .srl e2 (.c 4#64))
  let e4 : E := (.bin .and e3 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := (.bin .add (.bin .sll e0 (.c 1#64)) (.reg .x17)), r14 := (.bin .divu (.reg .x14) (.reg .x6)), r15 := e0, r28 := e4 }, [(⟨(some (.reg .x5)), 0x420#64⟩, (.bin (.st .b 7) (.bin (.st .b 6) (.bin (.st .b 5) (.bin (.st .b 4) (.ld (.bin .add (.reg .x5) (.c 0x420#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e1 (.c 15#64))) (.bin .and e2 (.c 15#64))) e4))], [.valid ⟨(some (.reg .x5)), 0x427#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x426#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x425#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x424#64⟩ 1]⟩, (.c 0x16b0#64), .fuel, 15, 21⟩
theorem last2 : (symRun { noAlias := true } (block 255 15) (addr 255) 15) = some last2.res := by rfl
abbrev finish.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x7) (.c 4#64))
  let e1 : E := (.bin .srl e0 (.c 4#64))
  let e2 : E := (.bin .srl e1 (.c 4#64))
  let e3 : E := (.bin .and e2 (.c 15#64))
  ⟨⟨{ RegFile.init with r7 := e2, r28 := e3 }, [(⟨(some (.reg .x5)), 0x428#64⟩, (.bin (.st .b 3) (.bin (.st .b 2) (.bin (.st .b 1) (.bin (.st .b 0) (.ld (.bin .add (.reg .x5) (.c 0x428#64))) (.bin .and (.reg .x7) (.c 15#64))) (.bin .and e0 (.c 15#64))) (.bin .and e1 (.c 15#64))) e3))], [.valid ⟨(some (.reg .x5)), 0x42b#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x42a#64⟩ 1, .valid ⟨(some (.reg .x5)), 0x429#64⟩ 1, .align8 (.reg .x5), .valid ⟨(some (.reg .x5)), 0x428#64⟩ 1]⟩, (.c 0x16e0#64), .fuel, 11, 11⟩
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
