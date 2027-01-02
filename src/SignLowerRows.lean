import SignAttachedLink
import SignLowerSeek
import Alias29StartBase

/-! The frame builder between the leaf routine and the lower tree's
first seek. Every row test and assignment runs on the signer image. -/
namespace Alias29.U2752.LowerFrames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer (image)
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def choose {α : Type} (l : Layer) (a b c : α) : α :=
  match l with
  | .ht0 => a
  | .ht1 => b
  | .ht2 => c

abbrev w (n : Nat) := BitVec.ofNat 64 n
def start (l : Layer) : Word := choose l 0x3780 0x4224 0x4d50
def count (l : Layer) : Nat := choose l 1024 1984 1024
def size (l : Layer) : Nat := choose l 117 129 119
def atRow (l : Layer) : Nat := choose l 63 73 63
def atTip (l : Layer) : Nat := choose l 93 104 94
def atSave (l : Layer) : Nat := choose l 106 118 108
def pc (l : Layer) (i : Nat) := start l + w (4*i)
def code (l : Layer) := (image.code.drop (((start l).toNat - 0x1000) / 4)).take (size l)
def part (l : Layer) (i n : Nat) := ((code l).drop i).take n

theorem code_length (l : Layer) : (code l).length = size l := by
  rw [code,List.length_take,List.length_drop,Signer.code_length]
  cases l <;> decide

theorem code_at (l : Layer) : CodeAt image (start l) (code l) := by
  apply CodeAt.of_take
  · cases l <;> decide
  · cases l <;> decide
  · rw [code_length]; cases l <;> decide
  · rw [code_length]; rfl

theorem here (l : Layer) (i n : Nat) (fits : i+n ≤ size l) :
    CodeAt image (pc l i) (part l i n) :=
  CodeAt.sub (code_at l) i n (by rw [code_length]; exact fits)

theorem count_le (l : Layer) : count l ≤ 1984 := by cases l <;> decide

/-- The root has no output list. The last arm of each layer is the
tip row, with modulus zero. -/
def schedule (l : Layer) (j : Nat) : Nat × Nat :=
  match l with
  | .ht0 =>
    if j < 2 then (124,0) else if j < 4 then (512,10611) else if j < 8 then (512,2430)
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
    ∃ t k, Steps image s k k t ∧ k ≤ cost ∧ t.pc = pc l (atRow l) ∧
      t.getReg .x17 = w (f j).1 ∧ t.getReg .x18 = w (f j).2 ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem

private theorem arm (l : Layer) (i lower n upper m cap : Nat)
    (ok : i+2+n ≤ size l ∧ upper ≤ 1984 ∧ n ≤ 4)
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
      arm .ht0 16 2 4 4 512 10611 (by decide) rfl rfl <|
      arm .ht0 22 4 4 8 512 2430 (by decide) rfl rfl <|
      arm .ht0 28 8 3 16 128 1214 (by decide) rfl rfl <|
      arm .ht0 33 16 3 32 128 448 (by decide) rfl rfl <|
      arm .ht0 38 32 3 64 32 293 (by decide) rfl rfl <|
      arm .ht0 43 64 3 128 16 129 (by decide) rfl rfl <|
      arm .ht0 48 128 3 256 16 74 (by decide) rfl rfl <|
      arm .ht0 53 256 3 512 1 64 (by decide) rfl rfl <|
      arm .ht0 58 512 3 1024 0 8 (by decide) rfl rfl (endRow .ht0 63)

end Alias29.U2752.LowerFrames
