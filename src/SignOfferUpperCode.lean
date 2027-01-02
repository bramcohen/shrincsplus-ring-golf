import SignOfferZeroDraw

/-! The three upper callbacks share the same instruction offsets.
Each literal multiplier, cutoff and table pointer comes from its own
slice of the 2,752-byte signer image. -/
namespace Alias29.U2752.Signer.OfferUpper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open OfferZero (program region at_region Saved input pair)


inductive Level where
  | one | two | three

def Level.idx : Level → Nat
  | .one => 1 | .two => 2 | .three => 3

theorem Level.lt (l : Level) : l.idx < 4 := by cases l <;> decide

/-- First instruction after the packet HASH. -/
def Level.entry : Level → Word
  | .one => 0x2690 | .two => 0x2c58 | .three => 0x31b4

def Level.splitPC (l : Level) := l.entry + 252
def Level.left : Level → Word
  | .one => 0x26200 | .two => 0x3e200 | .three => 0x27200
def Level.right : Level → Word
  | .one => 0x26e60 | .two => 0x3cf90 | .three => 0x26e68

abbrev est1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 48#64))
  let e3 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .srl e4 (.c 16#64))
  let e6 : E := (.bin .or e2 e5)
  let e7 : E := (.bin .mulhu e6 (.c 0xd41374c579afca24#64))
  let e8 : E := (.bin .srl e7 (.c 31#64))
  let e9 : E := (.bin .mul e8 (.c 0x304e6eaaf05fad8e#64))
  let e10 : E := (.ld (.reg .x12))
  let e11 : E := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (.c 0x304e6eaaf05fad8e#64), r9 := (.c 0x9a82b9be8a72#64), r11 := (.bin .sub e10 e9), r12 := (.bin .sub (.bin .sub (.bin .sub e4 (.bin .mul e8 (.c 0x9a82b9be8a72#64))) (.bin .mulhu e8 (.c 0x304e6eaaf05fad8e#64))) e11), r13 := e11 }, [], [.valid ⟨(some (.reg .x12)), 0#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8]⟩, (.c 0x2728#64), .fuel, 38, 50⟩
theorem est1 : (symRun {} (region 0x2690 38) 0x2690 38) = some est1.res := by rfl
abbrev est2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 48#64))
  let e3 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .srl e4 (.c 16#64))
  let e6 : E := (.bin .or e2 e5)
  let e7 : E := (.bin .mulhu e6 (.c 0xd4a5ae55afbfc9f8#64))
  let e8 : E := (.bin .srl e7 (.c 31#64))
  let e9 : E := (.bin .mul e8 (.c 0x4e2b0fce7921f512#64))
  let e10 : E := (.ld (.reg .x12))
  let e11 : E := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (.c 0x4e2b0fce7921f512#64), r9 := (.c 0x9a187a4e6f93#64), r11 := (.bin .sub e10 e9), r12 := (.bin .sub (.bin .sub (.bin .sub e4 (.bin .mul e8 (.c 0x9a187a4e6f93#64))) (.bin .mulhu e8 (.c 0x4e2b0fce7921f512#64))) e11), r13 := e11 }, [], [.valid ⟨(some (.reg .x12)), 0#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8]⟩, (.c 0x2cf0#64), .fuel, 38, 50⟩
theorem est2 : (symRun {} (region 0x2c58 38) 0x2c58 38) = some est2.res := by rfl
abbrev est3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll e1 (.c 48#64))
  let e3 : E := (.bin .add (.reg .x12) (.c 8#64))
  let e4 : E := (.ld e3)
  let e5 : E := (.bin .srl e4 (.c 16#64))
  let e6 : E := (.bin .or e2 e5)
  let e7 : E := (.bin .mulhu e6 (.c 0xd3164e86f0025c42#64))
  let e8 : E := (.bin .srl e7 (.c 31#64))
  let e9 : E := (.bin .mul e8 (.c 0xf4f905003ec01b47#64))
  let e10 : E := (.ld (.reg .x12))
  let e11 : E := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (.c 0xf4f905003ec01b47#64), r9 := (.c 0x9b3c06568ec4#64), r11 := (.bin .sub e10 e9), r12 := (.bin .sub (.bin .sub (.bin .sub e4 (.bin .mul e8 (.c 0x9b3c06568ec4#64))) (.bin .mulhu e8 (.c 0xf4f905003ec01b47#64))) e11), r13 := e11 }, [], [.valid ⟨(some (.reg .x12)), 0#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 16#64⟩ 8]⟩, (.c 0x324c#64), .fuel, 38, 50⟩
theorem est3 : (symRun {} (region 0x31b4 38) 0x31b4 38) = some est3.res := by rfl
abbrev cut1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x1a824d502#64) }, [], []⟩, (.ite .geu (.reg .x6) (.c 0x1a824d502#64) (.c 0x2770#64) (.c 0x275c#64)), .branch, 5, 5⟩
theorem cut1 : (symRun {} (region 0x2748 5) 0x2748 5) = some cut1.res := by rfl
abbrev cut2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x1a949f606#64) }, [], []⟩, (.ite .geu (.reg .x6) (.c 0x1a949f606#64) (.c 0x2d38#64) (.c 0x2d24#64)), .branch, 5, 5⟩
theorem cut2 : (symRun {} (region 0x2d10 5) 0x2d10 5) = some cut2.res := by rfl
abbrev cut3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x1a62ab230#64) }, [], []⟩, (.ite .geu (.reg .x6) (.c 0x1a62ab230#64) (.c 0x3294#64) (.c 0x3280#64)), .branch, 5, 5⟩
theorem cut3 : (symRun {} (region 0x326c 5) 0x326c 5) = some cut3.res := by rfl
abbrev carry1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x6) (.c 0xd90b#64))
  let e1 : E := (.bin .add (.reg .x2) (.c 32#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.ite .eq e0 e2 (.c 0x2778#64) (.c 0x2770#64)), .branch, 5, 8⟩
theorem carry1 : (symRun {} (region 0x275c 5) 0x275c 5) = some carry1.res := by rfl
abbrev carry2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x6) (.c 0xd9a1#64))
  let e1 : E := (.bin .add (.reg .x2) (.c 32#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.ite .eq e0 e2 (.c 0x2d40#64) (.c 0x2d38#64)), .branch, 5, 8⟩
theorem carry2 : (symRun {} (region 0x2d24 5) 0x2d24 5) = some carry2.res := by rfl
abbrev carry3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .remu (.reg .x6) (.c 0xd808#64))
  let e1 : E := (.bin .add (.reg .x2) (.c 32#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid ⟨(some (.reg .x2)), 32#64⟩ 8]⟩, (.ite .eq e0 e2 (.c 0x329c#64) (.c 0x3294#64)), .branch, 5, 8⟩
theorem carry3 : (symRun {} (region 0x3280 5) 0x3280 5) = some carry3.res := by rfl
abbrev hit1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x26200#64), r9 := (.c 0x26e60#64), r31 := (.reg .x1) }, [], []⟩, (.c 0x278c#64), .fuel, 5, 5⟩
theorem hit1 : (symRun {} (region 0x2778 5) 0x2778 5) = some hit1.res := by rfl
abbrev hit2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x3e200#64), r9 := (.c 0x3cf90#64), r31 := (.reg .x1) }, [], []⟩, (.c 0x2d54#64), .fuel, 5, 5⟩
theorem hit2 : (symRun {} (region 0x2d40 5) 0x2d40 5) = some hit2.res := by rfl
abbrev hit3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r8 := (.c 0x27200#64), r9 := (.c 0x26e68#64), r31 := (.reg .x1) }, [], []⟩, (.c 0x32b0#64), .fuel, 5, 5⟩
theorem hit3 : (symRun {} (region 0x329c 5) 0x329c 5) = some hit3.res := by rfl

theorem branches (l : Level) :
    OfferZero.Compare (l.entry + 152) (l.entry + 184) .x8 .x9 32 24 := by
  have h := at_region (l.entry + 152) 3 (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)
  cases l <;> exact ⟨fun s p => (h.fetch s p).trans rfl, fun s p => (h.tail.fetch s p).trans rfl,
    fun s p => (h.tail.tail.fetch s p).trans rfl, rfl, rfl⟩

/-- Reuse the HT0 five-instruction correction verbatim. -/
theorem adjustment (l : Level) :
    CodeAt program (l.entry + 164) (region 0x21d8 5) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem no (l : Level) :
    CodeAt program (l.entry + 224) [0x00000513,0x00008067] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

#print axioms branches
#print axioms adjustment
end Alias29.U2752.Signer.OfferUpper
