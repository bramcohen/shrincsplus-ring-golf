import SymIrAbbrev2752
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

abbrev est1.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 48))
  let e3 := (bA (eR .x12) (eC 8))
  let e4 := (.ld e3)
  let e5 := (bR e4 (eC 16))
  let e6 := (bO e2 e5)
  let e7 := (.bin .mulhu e6 (eC 0xd41374c579afca24))
  let e8 := (bR e7 (eC 31))
  let e9 := (bM e8 (eC 0x304e6eaaf05fad8e))
  let e10 := (.ld (eR .x12))
  let e11 := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (eC 0x304e6eaaf05fad8e), r9 := (eC 0x9a82b9be8a72), r11 := (bS e10 e9), r12 := (bS (bS (bS e4 (bM e8 (eC 0x9a82b9be8a72))) (.bin .mulhu e8 (eC 0x304e6eaaf05fad8e))) e11), r13 := e11 }, [], [.valid (mA .x12 0) 8, .valid (mA .x12 8) 8, .valid (mA .x12 16) 8]⟩, (eC 0x2728), .fuel, 38, 50⟩
theorem est1 : (symRun {} (region 0x2690 38) 0x2690 38) = some est1.res := by rfl
abbrev est2.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 48))
  let e3 := (bA (eR .x12) (eC 8))
  let e4 := (.ld e3)
  let e5 := (bR e4 (eC 16))
  let e6 := (bO e2 e5)
  let e7 := (.bin .mulhu e6 (eC 0xd4a5ae55afbfc9f8))
  let e8 := (bR e7 (eC 31))
  let e9 := (bM e8 (eC 0x4e2b0fce7921f512))
  let e10 := (.ld (eR .x12))
  let e11 := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (eC 0x4e2b0fce7921f512), r9 := (eC 0x9a187a4e6f93), r11 := (bS e10 e9), r12 := (bS (bS (bS e4 (bM e8 (eC 0x9a187a4e6f93))) (.bin .mulhu e8 (eC 0x4e2b0fce7921f512))) e11), r13 := e11 }, [], [.valid (mA .x12 0) 8, .valid (mA .x12 8) 8, .valid (mA .x12 16) 8]⟩, (eC 0x2cf0), .fuel, 38, 50⟩
theorem est2 : (symRun {} (region 0x2c58 38) 0x2c58 38) = some est2.res := by rfl
abbrev est3.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 48))
  let e3 := (bA (eR .x12) (eC 8))
  let e4 := (.ld e3)
  let e5 := (bR e4 (eC 16))
  let e6 := (bO e2 e5)
  let e7 := (.bin .mulhu e6 (eC 0xd3164e86f0025c42))
  let e8 := (bR e7 (eC 31))
  let e9 := (bM e8 (eC 0xf4f905003ec01b47))
  let e10 := (.ld (eR .x12))
  let e11 := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (eC 0xf4f905003ec01b47), r9 := (eC 0x9b3c06568ec4), r11 := (bS e10 e9), r12 := (bS (bS (bS e4 (bM e8 (eC 0x9b3c06568ec4))) (.bin .mulhu e8 (eC 0xf4f905003ec01b47))) e11), r13 := e11 }, [], [.valid (mA .x12 0) 8, .valid (mA .x12 8) 8, .valid (mA .x12 16) 8]⟩, (eC 0x324c), .fuel, 38, 50⟩
theorem est3 : (symRun {} (region 0x31b4 38) 0x31b4 38) = some est3.res := by rfl
abbrev cut1.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (eC 0x1a824d502) }, [], []⟩, (.ite .geu (eR .x6) (eC 0x1a824d502) (eC 0x2770) (eC 0x275c)), .branch, 5, 5⟩
theorem cut1 : (symRun {} (region 0x2748 5) 0x2748 5) = some cut1.res := by rfl
abbrev cut2.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (eC 0x1a949f606) }, [], []⟩, (.ite .geu (eR .x6) (eC 0x1a949f606) (eC 0x2d38) (eC 0x2d24)), .branch, 5, 5⟩
theorem cut2 : (symRun {} (region 0x2d10 5) 0x2d10 5) = some cut2.res := by rfl
abbrev cut3.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (eC 0x1a62ab230) }, [], []⟩, (.ite .geu (eR .x6) (eC 0x1a62ab230) (eC 0x3294) (eC 0x3280)), .branch, 5, 5⟩
theorem cut3 : (symRun {} (region 0x326c 5) 0x326c 5) = some cut3.res := by rfl
abbrev carry1.res : Result :=
  let e0 := (.bin .remu (eR .x6) (eC 0xd90b))
  let e1 := (bA (eR .x2) (eC 32))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid (mA .x2 32) 8]⟩, (.ite .eq e0 e2 (eC 0x2778) (eC 0x2770)), .branch, 5, 8⟩
theorem carry1 : (symRun {} (region 0x275c 5) 0x275c 5) = some carry1.res := by rfl
abbrev carry2.res : Result :=
  let e0 := (.bin .remu (eR .x6) (eC 0xd9a1))
  let e1 := (bA (eR .x2) (eC 32))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid (mA .x2 32) 8]⟩, (.ite .eq e0 e2 (eC 0x2d40) (eC 0x2d38)), .branch, 5, 8⟩
theorem carry2 : (symRun {} (region 0x2d24 5) 0x2d24 5) = some carry2.res := by rfl
abbrev carry3.res : Result :=
  let e0 := (.bin .remu (eR .x6) (eC 0xd808))
  let e1 := (bA (eR .x2) (eC 32))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid (mA .x2 32) 8]⟩, (.ite .eq e0 e2 (eC 0x329c) (eC 0x3294)), .branch, 5, 8⟩
theorem carry3 : (symRun {} (region 0x3280 5) 0x3280 5) = some carry3.res := by rfl
abbrev hit1.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0x26200), r9 := (eC 0x26e60), r31 := (eR .x1) }, [], []⟩, (eC 0x278c), .fuel, 5, 5⟩
theorem hit1 : (symRun {} (region 0x2778 5) 0x2778 5) = some hit1.res := by rfl
abbrev hit2.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0x3e200), r9 := (eC 0x3cf90), r31 := (eR .x1) }, [], []⟩, (eC 0x2d54), .fuel, 5, 5⟩
theorem hit2 : (symRun {} (region 0x2d40 5) 0x2d40 5) = some hit2.res := by rfl
abbrev hit3.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0x27200), r9 := (eC 0x26e68), r31 := (eR .x1) }, [], []⟩, (eC 0x32b0), .fuel, 5, 5⟩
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
