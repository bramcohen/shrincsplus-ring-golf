import SymIrAbbrev2752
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

abbrev estimate.res : Result :=
  let e0 := (bA (eR .x12) (eC 16))
  let e1 := (.ld e0)
  let e2 := (bL e1 (eC 48))
  let e3 := (bA (eR .x12) (eC 8))
  let e4 := (.ld e3)
  let e5 := (bR e4 (eC 16))
  let e6 := (bO e2 e5)
  let e7 := (.bin .mulhu e6 (eC 0xcfa0a99477f6713b))
  let e8 := (bR e7 (eC 31))
  let e9 := (bM e8 (eC 0x40afe5c2b067c1ba))
  let e10 := (.ld (eR .x12))
  let e11 := (.bin .sltu e10 e9)
  ⟨⟨{ RegFile.init with r6 := e8, r7 := e9, r8 := (eC 0x40afe5c2b067c1ba), r9 := (eC 0x9dd22f1b8c04), r11 := (bS e10 e9), r12 := (bS (bS (bS e4 (bM e8 (eC 0x9dd22f1b8c04))) (.bin .mulhu e8 (eC 0x40afe5c2b067c1ba))) e11), r13 := e11 }, [], [.valid (mA .x12 0) 8, .valid (mA .x12 8) 8, .valid (mA .x12 16) 8]⟩, (eC 0x1098), .fuel, 38, 50⟩
theorem estimate : (symRun {} (region 0x2134 38) 4096 38) = some estimate.res := by rfl
abbrev adjust.res : Result :=
  let e0 := (.bin .sltu (eR .x11) (eR .x8))
  ⟨⟨{ RegFile.init with r6 := (bA (eR .x6) (eC 1)), r11 := (bS (eR .x11) (eR .x8)), r12 := (bS (bS (eR .x12) (eR .x9)) e0), r13 := e0 }, [], []⟩, (eC 0x1014), .fuel, 5, 5⟩
theorem adjust : (symRun {} (region 0x21d8 5) 4096 5) = some adjust.res := by rfl
abbrev cutoff.res : Result :=
  ⟨⟨{ RegFile.init with r7 := (eC 0x19f403274) }, [], []⟩, (.ite .geu (eR .x6) (eC 0x19f403274) (eC 0x1028) (eC 0x1014)), .branch, 5, 5⟩
theorem cutoff : (symRun {} (region 0x21ec 5) 4096 5) = some cutoff.res := by rfl
abbrev carry.res : Result :=
  let e0 := (.bin .remu (eR .x6) (eC 0xd47e))
  let e1 := (bA (eR .x2) (eC 32))
  let e2 := (.ld e1)
  ⟨⟨{ RegFile.init with r6 := e0, r7 := e2 }, [], [.valid (mA .x2 32) 8]⟩, (.ite .eq e0 e2 (eC 0x101c) (eC 0x1014)), .branch, 5, 8⟩
theorem carry : (symRun {} (region 0x2200 5) 4096 5) = some carry.res := by rfl
abbrev hit.res : Result :=
  ⟨⟨{ RegFile.init with r8 := (eC 0x3e200), r9 := (eC 0x3cf98), r31 := (eR .x1) }, [], []⟩, (eC 0x1014), .fuel, 5, 5⟩
theorem hit : (symRun {} (region 0x221c 5) 4096 5) = some hit.res := by rfl
abbrev bucket.res : Result :=
  let e0 := (.ld (eR .x8))
  let e1 := (.ld (eR .x9))
  ⟨⟨{ RegFile.init with r5 := e0, r7 := (bM e0 e1), r15 := e1, r28 := (.bin .mulhu e0 e1) }, [], [.valid (mA .x9 0) 8, .valid (mA .x8 0) 8]⟩, (eC 0x1010), .fuel, 4, 10⟩
theorem bucket : (symRun {} (region 0x2230 4) 4096 4) = some bucket.res := by rfl
abbrev advance.res : Result :=
  let e0 := (.bin .sltu (eR .x11) (eR .x7))
  ⟨⟨{ RegFile.init with r8 := (bA (eR .x8) (eC 8)), r9 := (bA (eR .x9) (eC 0xfffffffffffffff8)), r11 := (bS (eR .x11) (eR .x7)), r12 := (bS (bS (eR .x12) (eR .x28)) e0), r29 := e0 }, [], []⟩, (eC 0xfe4), .jump, 7, 7⟩
theorem advance : (symRun {} (region 0x224c 7) 4096 7) = some advance.res := by rfl
abbrev prepareDiv.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (eR .x11), r11 := (eR .x12), r12 := (eR .x15) }, [], []⟩, (eC 0x100c), .fuel, 3, 3⟩
theorem prepareDiv : (symRun {} (region 0x2268 3) 4096 3) = some prepareDiv.res := by rfl
abbrev prepareLeft.res : Result :=
  ⟨⟨{ RegFile.init with r11 := (eR .x8), r13 := (eC 0x42000), r14 := (eC 11), r19 := (eR .x12) }, [], []⟩, (eC 0x1010), .fuel, 4, 4⟩
theorem prepareLeft : (symRun {} (region 0x2278 4) 4096 4) = some prepareLeft.res := by rfl
abbrev prepareRight.res : Result :=
  ⟨⟨{ RegFile.init with r10 := (eR .x19), r11 := (eR .x9), r14 := (eC 10) }, [], []⟩, (eC 0x100c), .fuel, 3, 3⟩
theorem prepareRight : (symRun {} (region 0x228c 3) 4096 3) = some prepareRight.res := by rfl

#print axioms divAt
end Alias29.U2752.Signer.OfferZero
