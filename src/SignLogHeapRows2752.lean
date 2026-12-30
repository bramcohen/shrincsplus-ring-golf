import SignLogSlice2752
import SignLowerStartup

/-! See docs/reduction/SignLogHeadInstall2752.md. -/
namespace Alias29.U2752.LogHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.PathWindow (slice slice_at slice_run Quiet)
open LowerFrames (choose w start size atRow pc count count_le)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

def words : Layer → List (BitVec 32)
  | .ht0 =>
    [0x00092337,0x04030313,0x00030213,0x00100413,0x000c04b7,0x00100693,0x00800713,0x00169793,
     0x00f41663,0x00078693,0xfff70713,0x00243813,0x00080863,0x07c00893,0x00000913,0x0c00006f,
     0x00443813,0x00080a63,0x20000893,0x00003937,0xe1890913,0x0a80006f,0x00843813,0x00080a63,
     0x20000893,0x00001937,0x9ec90913,0x0900006f,0x01043813,0x00080863,0x08000893,0x4be00913,
     0x07c0006f,0x02043813,0x00080863,0x08000893,0x1c000913,0x0680006f,0x04043813,0x00080863,
     0x02000893,0x12500913,0x0540006f,0x08043813,0x00080863,0x01000893,0x08100913,0x0400006f,
     0x10043813,0x00080863,0x01000893,0x04a00913,0x02c0006f,0x20043813,0x00080863,0x00100893,
     0x04000913,0x0180006f,0x40043813,0x00080863,0x00000893,0x00800913,0x0040006f,0x00922023,
     0x00922223,0x00591993,0x01348a33,0x01422423,0x01122623,0x013a0a33,0x03422823,0x03422a23,
     0x00291993,0x013a04b3,0x02922c23,0x013484b3,0x00092a37,0x00145993,0x00699993,0x014989b3,
     0x01322a23,0x00023c23,0x02088663,0x00741993,0x014989b3,0x01322823,0x40d409b3,0x01099993,
     0x01c71a13,0x0149e9b3,0x20000a13,0x0149e9b3,0x0380006f,0x00022823,0x40d409b3,0x20000a13,
     0x01447463,0x00040993,0x04800a13,0x033a0a33,0x00080ab7,0x015a0a33,0x03422423,0x01099993,
     0x10000a13,0x0149e9b3,0x03323023,0x04020213,0x00140413,0x40043993,0xe60992e3,0x00030213,
     0x00000393,0x2a4000ef,0x08300d93,0x000a2e37,0xfc0e0e13]
  | .ht1 =>
    [0x00092337,0x04030313,0x00030213,0x00100413,0x000c04b7,0x00100693,0x00900713,0x00169793,
     0x00f41663,0x00078693,0xfff70713,0x00243813,0x00080863,0x04e00893,0x00000913,0x0e80006f,
     0x00443813,0x00080a63,0x20000893,0x00002937,0x43690913,0x0d00006f,0x00843813,0x00080a63,
     0x20000893,0x00001937,0x8eb90913,0x0b80006f,0x01043813,0x00080863,0x10000893,0x4a100913,
     0x0a40006f,0x02043813,0x00080863,0x08300893,0x27300913,0x0900006f,0x04043813,0x00080863,
     0x02000893,0x15800913,0x07c0006f,0x08043813,0x00080863,0x01100893,0x08c00913,0x0680006f,
     0x0f843813,0x00080863,0x01000893,0x05100913,0x0540006f,0x10043813,0x00080863,0x00100893,
     0x05100913,0x0400006f,0x1f043813,0x00080863,0x00100893,0x04500913,0x02c0006f,0x3e043813,
     0x00080863,0x00100893,0x00900913,0x0180006f,0x7c043813,0x00080863,0x00000893,0x00300913,
     0x0040006f,0x00922023,0x00922223,0x00591993,0x01348a33,0x01422423,0x01122623,0x013a0a33,
     0x03422823,0x03422a23,0x00291993,0x013a04b3,0x02922c23,0x013484b3,0x00092a37,0x00145993,
     0x00699993,0x014989b3,0x01322a23,0x00023c23,0x02088863,0x00741993,0x014989b3,0x01322823,
     0x40d409b3,0x01099993,0x01c71a13,0x0149e9b3,0x00001a37,0x200a0a13,0x0149e9b3,0x03c0006f,
     0x00022823,0x40d409b3,0x40000a13,0x01447463,0xfe040993,0x04800a13,0x033a0a33,0x00080ab7,
     0x015a0a33,0x03422423,0x01099993,0x00001a37,0x100a0a13,0x0149e9b3,0x03323023,0x04020213,
     0x00140413,0x7c043993,0xe2099ae3,0x00030213,0x00000393,0xfd0ff0ef,0x08300d93,0x000b1e37,
     0xfc0e0e13]
  | .ht2 =>
    [0x00092337,0x04030313,0x00030213,0x00100413,0x000c04b7,0x00100693,0x00800713,0x00169793,
     0x00f41663,0x00078693,0xfff70713,0x00243813,0x00080863,0x05a00893,0x00000913,0x0c00006f,
     0x00443813,0x00080a63,0x20000893,0x00003937,0xaec90913,0x0a80006f,0x00843813,0x00080a63,
     0x20000893,0x00001937,0x9b290913,0x0900006f,0x01043813,0x00080863,0x08000893,0x4d500913,
     0x07c0006f,0x02043813,0x00080863,0x07800893,0x1ca00913,0x0680006f,0x04043813,0x00080863,
     0x02000893,0x12500913,0x0540006f,0x08043813,0x00080863,0x02000893,0x08700913,0x0400006f,
     0x10043813,0x00080863,0x00800893,0x06900913,0x02c0006f,0x20043813,0x00080863,0x00100893,
     0x04000913,0x0180006f,0x40043813,0x00080863,0x00000893,0x00800913,0x0040006f,0x00922023,
     0x00922223,0x00591993,0x01348a33,0x01422423,0x01122623,0x013a0a33,0x03422823,0x03422a23,
     0x00291993,0x013a04b3,0x02922c23,0x013484b3,0x00092a37,0x00145993,0x00699993,0x014989b3,
     0x01322a23,0x00023c23,0x02088863,0x00741993,0x014989b3,0x01322823,0x40d409b3,0x01099993,
     0x01c71a13,0x0149e9b3,0x00002a37,0x200a0a13,0x0149e9b3,0x03c0006f,0x00022823,0x40d409b3,
     0x20000a13,0x01447463,0x00040993,0x04800a13,0x033a0a33,0x00080ab7,0x015a0a33,0x03422423,
     0x01099993,0x00002a37,0x100a0a13,0x0149e9b3,0x03323023,0x04020213,0x00140413,0x40043993,
     0xe4099ee3,0x00030213,0x00000393,0xccdfe0ef,0x08300d93,0x000a2e37,0xfc0e0e13]

def part (l : Layer) (i n : Nat) := ((words l).drop i).take n
def block (l : Layer) := slice (start l) (words l)

theorem code_length (l : Layer) : (words l).length = LowerFrames.size l := by cases l <;> rfl

theorem code_at (l : Layer) : CodeAt (block l) (start l) (words l) :=
  slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)

theorem installed (l : Layer) : CodeAt SignerLog.image (start l) (words l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem here (l : Layer) (i n : Nat) (fits : i+n ≤ LowerFrames.size l) :
    CodeAt (block l) (pc l i) (part l i n) :=
  CodeAt.sub (code_at l) i n (by rw [code_length]; exact fits)

/-- The root has no output list. The last arm of each layer is the
tip row, with modulus zero. -/
def schedule (l : Layer) (j : Nat) : Nat × Nat :=
  match l with
  | .ht0 =>
    if j < 2 then (124,0) else if j < 4 then (512,11800) else if j < 8 then (512,2540)
    else if j < 16 then (128,1214) else if j < 32 then (128,448) else if j < 64 then (32,293)
    else if j < 128 then (16,129) else if j < 256 then (16,74) else if j < 512 then (1,64)
    else if j < 1024 then (0,8) else (0,0)
  | .ht1 =>
    if j < 2 then (78,0) else if j < 4 then (512,9270) else if j < 8 then (512,2283)
    else if j < 16 then (256,1185) else if j < 32 then (131,627) else if j < 64 then (32,344)
    else if j < 128 then (17,140) else if j < 248 then (16,81) else if j < 256 then (1,81)
    else if j < 496 then (1,69) else if j < 992 then (1,9) else if j < 1984 then (0,3) else (0,0)
  | .ht2 =>
    if j < 2 then (90,0) else if j < 4 then (512,10988) else if j < 8 then (512,2482)
    else if j < 16 then (128,1237) else if j < 32 then (120,458) else if j < 64 then (32,293)
    else if j < 128 then (32,135) else if j < 256 then (8,105) else if j < 512 then (1,64)
    else if j < 1024 then (0,8) else (0,0)

def modulus (l : Layer) (j : Nat) := (schedule l j).1
def capacity (l : Layer) (j : Nat) := (schedule l j).2

theorem tip_test (l : Layer) (j : Nat) : w (modulus l j) = 0 ↔ count l / 2 ≤ j := by
  cases l <;> simp only [count,choose,modulus,schedule] <;> split_ifs <;>
    constructor <;> intro h <;> first | decide | omega | exact absurd h (by decide)

private def test (l : Layer) (i n upper : Nat) : Result :=
  let bit := E.bin .sltu (.reg .x8) (.c (w upper))
  ⟨⟨{RegFile.init with r16 := bit},[],[]⟩,
    .ite .eq bit (.c 0) (.c (pc l (i+2+n))) (.c (pc l (i+2))),.branch,2,2⟩

private def assign (l : Layer) (n m cap : Nat) : Result :=
  ⟨⟨{RegFile.init with r17 := .c (w m),r18 := .c (w cap)},[],[]⟩,
    .c (pc l (atRow l)),.jump,n,n⟩

def Selects (l : Layer) (i lower cost : Nat) (f : Nat → Nat × Nat) : Prop :=
  ∀ s : MachineState, s.pc = pc l i → ∀ j, lower ≤ j → j < count l →
    s.getReg .x8 = w j →
    ∃ t k, Steps (block l) s k k t ∧ k ≤ cost ∧ t.pc = pc l (atRow l) ∧
      t.getReg .x17 = w (f j).1 ∧ t.getReg .x18 = w (f j).2 ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem

private theorem arm (l : Layer) (i lower n upper m cap : Nat)
    (ok : i+2+n ≤ LowerFrames.size l ∧ upper ≤ 1984 ∧ n ≤ 4)
    (branch : symRun {} (part l i 2) (pc l i) 2 = some (test l i n upper))
    (body : symRun {} (part l (i+2) n) (pc l (i+2)) n = some (assign l n m cap))
    {cost : Nat} {f : Nat → Nat × Nat}
    (rest : Selects l (i+2+n) upper (4+cost) f) :
    Selects l i lower (4+(cost+2)) (fun j => if j < upper then (m,cap) else f j) := by
  intro s hp j _ hj ix
  have := count_le l
  let u := (test l i n upper).toState s
  have beginRow := symRun_sound branch (here l i 2 (by omega)) s hp True.intro
  have next : u.pc = if j < upper then pc l (i+2) else pc l (i+2+n) := by
    change (if ((if (s.getReg .x8).ult (w upper) then 1#64 else 0#64) == 0)
      then pc l (i+2+n) else pc l (i+2)) = _
    rw [ix,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    by_cases lt : j < upper <;> simp [lt]
  by_cases lt : j < upper
  · rw [if_pos lt] at next
    have done := symRun_sound body (here l _ _ ok.1) u next True.intro
    dsimp only
    rw [if_pos lt]
    refine ⟨_,2+n,beginRow.trans done,by omega,rfl,rfl,rfl,?_,rfl⟩
    intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · rw [if_neg lt] at next
    obtain ⟨t,k,run,bound,pc',rm,rc,kept,mem⟩ := rest u next j (by omega) hj ix
    dsimp only
    rw [if_neg lt]
    refine ⟨t,2+k,beginRow.trans run,by omega,pc',rm,rc,?_,mem⟩
    intro r hr
    rw [kept r hr]
    cases r <;> first | rfl | exact absurd hr (by decide)

private theorem endRow (l : Layer) (i : Nat) : Selects l i (count l) (4+0) (fun _ => (0,0)) := by
  intro s hp j lo hi; omega

theorem rows (l : Layer) : Selects l 11 1 (choose l 24 28 24) (schedule l) := by
  cases l
  · exact arm .ht2 11 1 3 2 90 0 (by decide) rfl rfl <|
      arm .ht2 16 2 4 4 512 10988 (by decide) rfl rfl <|
      arm .ht2 22 4 4 8 512 2482 (by decide) rfl rfl <|
      arm .ht2 28 8 3 16 128 1237 (by decide) rfl rfl <|
      arm .ht2 33 16 3 32 120 458 (by decide) rfl rfl <|
      arm .ht2 38 32 3 64 32 293 (by decide) rfl rfl <|
      arm .ht2 43 64 3 128 32 135 (by decide) rfl rfl <|
      arm .ht2 48 128 3 256 8 105 (by decide) rfl rfl <|
      arm .ht2 53 256 3 512 1 64 (by decide) rfl rfl <|
      arm .ht2 58 512 3 1024 0 8 (by decide) rfl rfl (endRow .ht2 63)
  · exact arm .ht1 11 1 3 2 78 0 (by decide) rfl rfl <|
      arm .ht1 16 2 4 4 512 9270 (by decide) rfl rfl <|
      arm .ht1 22 4 4 8 512 2283 (by decide) rfl rfl <|
      arm .ht1 28 8 3 16 256 1185 (by decide) rfl rfl <|
      arm .ht1 33 16 3 32 131 627 (by decide) rfl rfl <|
      arm .ht1 38 32 3 64 32 344 (by decide) rfl rfl <|
      arm .ht1 43 64 3 128 17 140 (by decide) rfl rfl <|
      arm .ht1 48 128 3 248 16 81 (by decide) rfl rfl <|
      arm .ht1 53 248 3 256 1 81 (by decide) rfl rfl <|
      arm .ht1 58 256 3 496 1 69 (by decide) rfl rfl <|
      arm .ht1 63 496 3 992 1 9 (by decide) rfl rfl <|
      arm .ht1 68 992 3 1984 0 3 (by decide) rfl rfl (endRow .ht1 73)
  · exact arm .ht0 11 1 3 2 124 0 (by decide) rfl rfl <|
      arm .ht0 16 2 4 4 512 11800 (by decide) rfl rfl <|
      arm .ht0 22 4 4 8 512 2540 (by decide) rfl rfl <|
      arm .ht0 28 8 3 16 128 1214 (by decide) rfl rfl <|
      arm .ht0 33 16 3 32 128 448 (by decide) rfl rfl <|
      arm .ht0 38 32 3 64 32 293 (by decide) rfl rfl <|
      arm .ht0 43 64 3 128 16 129 (by decide) rfl rfl <|
      arm .ht0 48 128 3 256 16 74 (by decide) rfl rfl <|
      arm .ht0 53 256 3 512 1 64 (by decide) rfl rfl <|
      arm .ht0 58 512 3 1024 0 8 (by decide) rfl rfl (endRow .ht0 63)

end Alias29.U2752.LogHeap
