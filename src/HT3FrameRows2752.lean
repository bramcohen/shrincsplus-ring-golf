import Alias29RvTactic
import Alias29StartBase
import KeygenImage2752
import SignImage2752
import Uniform2752TopScan

/-! The 128 instructions of _frames in generators/ht3_image_2752.py.
Use the keygen instruction slice as the relocatable program, and check
the same slice at its position in the packed signer. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1200000

def code := (Keygen.Image2752.treeWords.drop 13).take 128
def program : Image := ⟨code, []⟩

theorem keygen_at : CodeAt Keygen.Image2752.image 0x117c code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 16000 in
theorem signer_at : CodeAt Signer.image 0x583c code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

def pc (i : Nat) := 0x1000#64 + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (code.drop i).take n

theorem here (i n : Nat) (fits : i+n ≤ 128) : CodeAt program (pc i) (part i n) :=
  CodeAt.sub (CodeAt.self code (by decide)) i n fits

/-- A pair of SLTIU and BEQ instructions skips the arm when x8 is
at least the upper bound. -/
private def test (i n upper : Nat) : Result :=
  let bit := E.bin .sltu (.reg .x8) (.c (BitVec.ofNat 64 upper))
  ⟨⟨{RegFile.init with r16 := bit}, [], []⟩,
    .ite .eq bit (.c 0) (.c (pc (i+2+n))) (.c (pc (i+2))), .branch, 2, 2⟩

private def assign (n m cap : Nat) : Result :=
  ⟨⟨{RegFile.init with r17 := .c (BitVec.ofNat 64 m), r18 := .c (BitVec.ofNat 64 cap)},
    [], []⟩, .c 0x1120, .jump, n, n⟩

private def Selects (i lower cost : Nat) (f : Nat → Nat × Nat) : Prop :=
  ∀ s : MachineState, s.pc = pc i → ∀ j, lower ≤ j → j < 824 →
    s.getReg .x8 = BitVec.ofNat 64 j →
    ∃ t k, Steps program s k k t ∧ k ≤ cost ∧ t.pc = pc 72 ∧
      t.getReg .x17 = BitVec.ofNat 64 (f j).1 ∧
      t.getReg .x18 = BitVec.ofNat 64 (f j).2 ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem

private theorem arm (i lower n upper m cap : Nat)
    (ok : i + 2 + n ≤ 128 ∧ upper ≤ 824 ∧ n ≤ 4)
    (branch : symRun {} (part i 2) (pc i) 2 = some (test i n upper))
    (body : symRun {} (part (i+2) n) (pc (i+2)) n = some (assign n m cap))
    {cost : Nat} {f : Nat → Nat × Nat}
    (rest : Selects (i+2+n) upper (4+cost) f) :
    Selects i lower (4+(cost+2)) (fun j => if j < upper then (m,cap) else f j) := by
  intro s hp j _ hj ix
  let u := (test i n upper).toState s
  have start : Steps program s 2 2 u := symRun_sound branch (here i 2 (by omega)) s hp True.intro
  have next : u.pc = if j < upper then pc (i+2) else pc (i+2+n) := by
    change (if ((if (s.getReg .x8).ult (BitVec.ofNat 64 upper) then 1#64 else 0#64) == 0)
      then pc (i+2+n) else pc (i+2)) = _
    rw [ix, BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases lt : j < upper <;> simp [lt]
  by_cases lt : j < upper
  · rw [if_pos lt] at next
    have done : Steps program u n n ((assign n m cap).toState u) :=
      symRun_sound body (here _ _ ok.1) u next True.intro
    dsimp only
    rw [if_pos lt]
    refine ⟨_,_, start.trans done, by omega, rfl,rfl,rfl, ?_, rfl⟩
    intro r hr
    cases r <;> first | rfl | exact absurd hr (by decide)
  · rw [if_neg lt] at next
    obtain ⟨t,k,run,bound,pc',rm,rc,kept,mem⟩ := rest u next j (by omega) hj ix
    dsimp only
    rw [if_neg lt]
    refine ⟨t,_, start.trans run, by omega, pc',rm,rc, ?_, mem⟩
    intro r hr
    rw [kept r hr]
    cases r <;> first | rfl | exact absurd hr (by decide)

private def schedule (j : Nat) : Nat × Nat :=
  if j < 2 then (524288,0) else if j < 4 then (256,7183)
  else if j < 8 then (128,1492) else if j < 16 then (56,543)
  else if j < 32 then (32,263) else if j < 64 then (16,180)
  else if j < 103 then (16,144) else if j < 128 then (1,144)
  else if j < 206 then (1,140) else if j < 256 then (1,14)
  else if j < 412 then (1,13) else if j < 824 then (0,5) else (0,0)

private theorem arms : Selects 11 1 28 schedule := by
  have last : Selects 72 824 (4+0) (fun _ => (0,0)) := by
    intro s hp j lo hi
    omega
  exact arm 11 1 3 2 524288 0 (by decide) rfl rfl <|
    arm 16 2 4 4 256 7183 (by decide) rfl rfl <|
    arm 22 4 3 8 128 1492 (by decide) rfl rfl <|
    arm 27 8 3 16 56 543 (by decide) rfl rfl <|
    arm 32 16 3 32 32 263 (by decide) rfl rfl <|
    arm 37 32 3 64 16 180 (by decide) rfl rfl <|
    arm 42 64 3 103 16 144 (by decide) rfl rfl <|
    arm 47 103 3 128 1 144 (by decide) rfl rfl <|
    arm 52 128 3 206 1 140 (by decide) rfl rfl <|
    arm 57 206 3 256 1 14 (by decide) rfl rfl <|
    arm 62 256 3 412 1 13 (by decide) rfl rfl <|
    arm 67 412 3 824 0 5 (by decide) rfl rfl last

/-- The root uses no output list and the tips have no join modulus. -/
def modulus (j : Nat) := if j < 412 then (Uniform2752.Top.row j).modulus else 0
def capacity (j : Nat) := if j < 2 then 0 else Uniform2752.Top.cap j

-- HT3FrameSchedule2752.md
private theorem agree : ∀ j : Fin 824, schedule j.val = (modulus j.val, capacity j.val) := by
  intro j
  have step (q : Prop) [Decidable q] (v : Uniform2752.Top.Row)
      (x : Nat × Nat) (r : Uniform2752.Top.Row) (tail : (r.modulus,r.target) = x) :
      ((if q then v else r).modulus,(if q then v else r).target) =
        (if q then (v.modulus,v.target) else x) := by
    split
    · rfl
    · exact tail
  by_cases inner : j.val < 412
  · simp only [schedule,modulus,capacity,Uniform2752.Top.cap,Uniform2752.Top.row,if_pos inner]
    by_cases first : j.val < 2
    · rw [if_pos first,if_pos first,if_pos first]
    · rw [if_neg first,if_neg first,if_neg first]
      symm
      iterate 9 apply step
      rfl
  · have past (n : Nat) (le : n ≤ 412) : ¬ j.val < n :=
      fun lt => inner (Nat.lt_of_lt_of_le lt le)
    simp only [schedule,modulus,capacity,Uniform2752.Top.cap,if_neg inner,if_pos j.isLt,
      if_neg (past 2 (by decide)),if_neg (past 4 (by decide)),if_neg (past 8 (by decide)),
      if_neg (past 16 (by decide)),if_neg (past 32 (by decide)),if_neg (past 64 (by decide)),
      if_neg (past 103 (by decide)),if_neg (past 128 (by decide)),if_neg (past 206 (by decide)),
      if_neg (past 256 (by decide))]

#print axioms agree

theorem rows {s : MachineState} {j : Nat} (hp : s.pc = pc 11)
    (lo : 1 ≤ j) (hi : j < 824) (ix : s.getReg .x8 = BitVec.ofNat 64 j) :
    ∃ t k, Steps program s k k t ∧ k ≤ 28 ∧ t.pc = pc 72 ∧
      t.getReg .x17 = BitVec.ofNat 64 (modulus j) ∧
      t.getReg .x18 = BitVec.ofNat 64 (capacity j) ∧
      RegsPreserved [.x16,.x17,.x18] s t ∧ t.mem = s.mem := by
  have eq : schedule j = (modulus j, capacity j) := agree ⟨j,hi⟩
  have run := arms s hp j lo hi ix
  rw [eq] at run
  exact run

#print axioms signer_at
#print axioms keygen_at
#print axioms rows
end Alias29.U2752.HT3.Frames
