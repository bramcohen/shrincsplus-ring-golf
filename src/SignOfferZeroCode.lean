import Images2752
import Alias29StartDiv
import DrawResidualWords
import VerificationDrawEstimate
import Uniform2752Draw
import Uniform2752Unrank

/-! The HT0 offer callback, from the answer through the two return
links to the shared digit loop. Each slice comes from the signer. -/
namespace Alias29.U2752.Signer.OfferZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

abbrev program := legacy2752.image .sign

def region (pc : Word) (n : Nat) :=
  (program.code.drop ((pc.toNat - 0x1000) / 4)).take n

theorem at_region (pc : Word) (n : Nat)
    (lo : 0x1000 ≤ pc.toNat) (al : pc.toNat % 4 = 0)
    (h : (pc.toNat - 0x1000) / 4 + n ≤ 7964) : CodeAt program pc (region pc n) := by
  have len : program.code.length = 7964 := Signer.code_length
  refine ⟨lo, al, ?_, List.take_prefix _ _⟩
  rw [region,List.length_take,List.length_drop,len]
  omega

theorem divAt : CodeAt program 0x151c Alias29.Images.Startup.CODE_divmod_128_64 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev estimate.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 48#64))
  let e3 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .srl e4 (.c 16#64))
  let e6 : E := (.bin .or e2 e5)
  let e7 : E := (.bin .mulhu e6 (.c 0xcfa0a99477f6713b#64))
  let e8 : E := (.bin .srl e7 (.c 31#64))
  let e9 : E := (.bin .mul e8 (.c 0x40afe5c2b067c1ba#64))
  let e10 : E := (.ld (.reg .x12))
  let e11 : E := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (.c 0x40afe5c2b067c1ba#64), r9 := (.c 0x9dd22f1b8c04#64), r11 := (.bin .sub e10 e9), r12 := (.bin .sub (.bin .sub (.bin .sub e4 (.bin .mul e8 (.c 0x9dd22f1b8c04#64))) (.bin .mulhu e8 (.c 0x40afe5c2b067c1ba#64))) e11), r13 := e11 }, [], [.valid ⟨(some (.reg .x12)), 0#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8]⟩, (.c 0x1098#64), .fuel, 38, 50⟩
theorem estimate : (symRun {} (region 0x2134 38) 4096 38) = some estimate.res := by rfl
abbrev adjust.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x11) (.reg .x8))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x6) (.c 1#64)), r11 := (.bin .sub (.reg .x11) (.reg .x8)), r12 := (.bin .sub (.bin .sub (.reg .x12) (.reg .x9)) e0), r13 := e0 }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem adjust : (symRun {} (region 0x21d8 5) 4096 5) = some adjust.res := by rfl
abbrev cutoff.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x19f403274#64) }, [], []⟩, (.ite .geu (.reg .x6) (.c 0x19f403274#64) (.c 0x1028#64) (.c 0x1014#64)), .branch, 5, 5⟩
theorem cutoff : (symRun {} (region 0x21ec 5) 4096 5) = some cutoff.res := by rfl
abbrev carry.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x6) (.c 0xd47e#64))
  let e1 : E := (.bin .add (.reg .x2) (.c 32#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.ite .eq e0 e2 (.c 0x101c#64) (.c 0x1014#64)), .branch, 5, 8⟩
theorem carry : (symRun {} (region 0x2200 5) 4096 5) = some carry.res := by rfl
abbrev hit.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x3e200#64), r9 := (.c 0x3cf98#64), r31 := (.reg .x1) }, [], []⟩, (.c 0x1014#64), .fuel, 5, 5⟩
theorem hit : (symRun {} (region 0x221c 5) 4096 5) = some hit.res := by rfl
abbrev bucket.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.ld (.reg .x9))
  ⟨⟨{ RegFile.init with r5 := e0, r7 := (.bin .mul e0 e1), r15 := e1, r28 := (.bin .mulhu e0 e1) }, [], [.valid ⟨(some (.reg .x9)), 0#64⟩ 8, .valid ⟨(some (.reg .x8)), 0#64⟩ 8]⟩, (.c 0x1010#64), .fuel, 4, 10⟩
theorem bucket : (symRun {} (region 0x2230 4) 4096 4) = some bucket.res := by rfl
abbrev advance.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x11) (.reg .x7))
  ⟨⟨{ RegFile.init with r8 := (.bin .add (.reg .x8) (.c 8#64)), r9 := (.bin .add (.reg .x9) (.c 0xfffffffffffffff8#64)), r11 := (.bin .sub (.reg .x11) (.reg .x7)), r12 := (.bin .sub (.bin .sub (.reg .x12) (.reg .x28)) e0), r29 := e0 }, [], []⟩, (.c 0xfe4#64), .jump, 7, 7⟩
theorem advance : (symRun {} (region 0x224c 7) 4096 7) = some advance.res := by rfl
abbrev prepareDiv.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x11), r11 := (.reg .x12), r12 := (.reg .x15) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem prepareDiv : (symRun {} (region 0x2268 3) 4096 3) = some prepareDiv.res := by rfl
abbrev prepareLeft.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r11 := (.reg .x8), r13 := (.c 0x42000#64), r14 := (.c 11#64), r19 := (.reg .x12) }, [], []⟩, (.c 0x1010#64), .fuel, 4, 4⟩
theorem prepareLeft : (symRun {} (region 0x2278 4) 4096 4) = some prepareLeft.res := by rfl
abbrev prepareRight.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r10 := (.reg .x19), r11 := (.reg .x9), r14 := (.c 10#64) }, [], []⟩, (.c 0x100c#64), .fuel, 3, 3⟩
theorem prepareRight : (symRun {} (region 0x228c 3) 4096 3) = some prepareRight.res := by rfl

#print axioms divAt
end Alias29.U2752.Signer.OfferZero
