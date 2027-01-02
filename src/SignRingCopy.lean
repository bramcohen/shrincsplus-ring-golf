import SignHistoryRetry

/-! The row-2 copy blocks in generators/sign_image_2752.py. The first loop
packs 44 sibling triples at a 24-byte stride. The second copies the active
row into records with an eight-byte gap between successive triples. -/
namespace Alias29.U2752.Signer.Scan.Row2
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

def setupCode : List (BitVec 32) :=
  [0x00002337, 0x000703b7, 0x01838393, 0x00033403, 0x0083b023, 0x00833403,
   0x0083b423, 0x01033403, 0x0083b823, 0x06030313, 0x04838393, 0x02c00493]
def siblingCode : List (BitVec 32) :=
  [0x00033403, 0x0083b023, 0x00833403, 0x0083b423, 0x01033403,
   0x0083b823, 0x02030313, 0x01838393, 0xfff48493, 0xfc049ee3]
def sizeCode : List (BitVec 32) :=
  [0x84813303, 0x00100d13, 0x006d1d33, 0x003d1393, 0x00044437]
def rowCode : List (BitVec 32) :=
  [0x0009b683, 0x00d43023, 0x0089b683, 0x00d43423, 0x0109b683,
   0x00d43823, 0x02098993, 0x02040413, 0xfff38393, 0xfc039ee3]

private theorem code_at :
    CodeAt image 0x6cf8 (setupCode ++ siblingCode ++ sizeCode ++ rowCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem setup_at : CodeAt image 0x6cf8 setupCode := CodeAt.sub code_at 0 12 (by decide)
theorem sibling_at : CodeAt image 0x6d28 siblingCode := CodeAt.sub code_at 12 10 (by decide)
theorem size_at : CodeAt image 0x6d50 sizeCode := CodeAt.sub code_at 22 5 (by decide)
theorem row_at : CodeAt image 0x6d64 rowCode := CodeAt.sub code_at 27 10 (by decide)

abbrev setup.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.c 0x2010#64))
  ⟨⟨{ RegFile.init with r6 := (.c 0x2060#64), r7 := (.c 0x70060#64), r8 := e0, r9 := (.c 44#64) }, [(⟨none, 0x70028#64⟩, e0), (⟨none, 0x70020#64⟩, (.ld (.c 0x2008#64))), (⟨none, 0x70018#64⟩, (.ld (.c 0x2000#64)))], []⟩, (.c 0x6d28#64), .fuel, 12, 12⟩
theorem setup : (symRun {} setupCode 0x6cf8 12) = some setup.res := by rfl
abbrev sibling.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x6) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add (.reg .x9) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := (.bin .add (.reg .x6) (.c 32#64)), r7 := (.bin .add (.reg .x7) (.c 24#64)), r8 := e1, r9 := e2 }, [(⟨(some (.reg .x7)), 16#64⟩, e1), (⟨(some (.reg .x7)), 8#64⟩, (.ld (.bin .add (.reg .x6) (.c 8#64)))), (⟨(some (.reg .x7)), 0#64⟩, (.ld (.reg .x6)))], [.valid ⟨(some (.reg .x7)), 16#64⟩ 8, .ne ⟨(some (.reg .x6)), 16#64⟩ ⟨(some (.reg .x7)), 0#64⟩, .ne ⟨(some (.reg .x6)), 16#64⟩ ⟨(some (.reg .x7)), 8#64⟩, .valid ⟨(some (.reg .x6)), 16#64⟩ 8, .valid ⟨(some (.reg .x7)), 8#64⟩ 8, .ne ⟨(some (.reg .x6)), 8#64⟩ ⟨(some (.reg .x7)), 0#64⟩, .valid ⟨(some (.reg .x6)), 8#64⟩ 8, .valid ⟨(some (.reg .x7)), 0#64⟩ 8, .valid ⟨(some (.reg .x6)), 0#64⟩ 8]⟩, (.ite .ne e2 (.c 0#64) (.c 0x6d28#64) (.c 0x6d50#64)), .branch, 10, 10⟩
theorem sibling : (symRun { noAlias := true } siblingCode 0x6d28 10) = some sibling.res := by rfl
abbrev size.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 0xfffffffffffff848#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll (.c 1#64) e1)
  ⟨⟨{ RegFile.init with r6 := e1, r7 := (.bin .sll e2 (.c 3#64)), r8 := (.c 0x44000#64), r26 := e2 }, [], [.valid ⟨(some (.reg .x2)), 0xfffffffffffff848#64⟩ 8]⟩, (.c 0x6d64#64), .fuel, 5, 5⟩
theorem size : (symRun {} sizeCode 0x6d50 5) = some size.res := by rfl
abbrev row.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x7) (.c 0xffffffffffffffff#64))
  let e1 : E := (.bin .add (.reg .x19) (.c 16#64))
  let e2 : E := (.ld e1)
  ⟨⟨{ RegFile.init with r7 := e0, r8 := (.bin .add (.reg .x8) (.c 32#64)), r13 := e2, r19 := (.bin .add (.reg .x19) (.c 32#64)) }, [(⟨(some (.reg .x8)), 16#64⟩, e2), (⟨(some (.reg .x8)), 8#64⟩, (.ld (.bin .add (.reg .x19) (.c 8#64)))), (⟨(some (.reg .x8)), 0#64⟩, (.ld (.reg .x19)))], [.valid ⟨(some (.reg .x8)), 16#64⟩ 8, .ne ⟨(some (.reg .x19)), 16#64⟩ ⟨(some (.reg .x8)), 0#64⟩, .ne ⟨(some (.reg .x19)), 16#64⟩ ⟨(some (.reg .x8)), 8#64⟩, .valid ⟨(some (.reg .x19)), 16#64⟩ 8, .valid ⟨(some (.reg .x8)), 8#64⟩ 8, .ne ⟨(some (.reg .x19)), 8#64⟩ ⟨(some (.reg .x8)), 0#64⟩, .valid ⟨(some (.reg .x19)), 8#64⟩ 8, .valid ⟨(some (.reg .x8)), 0#64⟩ 8, .valid ⟨(some (.reg .x19)), 0#64⟩ 8]⟩, (.ite .ne e0 (.c 0#64) (.c 0x6d64#64) (.c 0x6d8c#64)), .branch, 10, 10⟩
theorem row : (symRun { noAlias := true } rowCode 0x6d64 10) = some row.res := by rfl

inductive Mode where
  | siblings | labels

def srcReg : Mode → Reg
  | .siblings => .x6
  | .labels => .x19

def dstReg : Mode → Reg
  | .siblings => .x7
  | .labels => .x8

def countReg : Mode → Reg
  | .siblings => .x9
  | .labels => .x7

def clobber : Mode → List Reg
  | .siblings => [.x6,.x7,.x8,.x9]
  | .labels => [.x7,.x8,.x13,.x19]

def stride : Mode → Nat
  | .siblings => 24
  | .labels => 32

def loopPC : Mode → Word
  | .siblings => 0x6d28
  | .labels => 0x6d64

def endPC : Mode → Word
  | .siblings => 0x6d50
  | .labels => 0x6d8c

def word (n : Nat) : Word := BitVec.ofNat 64 n

def Lane (k : Word) : Prop := k = 0 ∨ k = 8 ∨ k = 16

def copy (s : MachineState) (x y p : Word) : Word :=
  if p = y + 16 then s.getMem (x + 16)
  else if p = y + 8 then s.getMem (x + 8)
  else if p = y then s.getMem x else s.getMem p

theorem copy_here (s : MachineState) (x y : Word) {k : Word} (hk : Lane k) :
    copy s x y (y+k) = s.getMem (x+k) := by
  have ne (i j : Word) (h : i ≠ j) : y + i ≠ y + j :=
    fun e => h (BitVec.add_right_inj _ |>.mp e)
  have z : y + (0 : Word) = y := BitVec.add_zero _
  rcases hk with rfl|rfl|rfl
  · rw [copy, if_neg (ne 0 16 (by decide)), if_neg (ne 0 8 (by decide)), if_pos z,
      show x + (0 : Word) = x from BitVec.add_zero _]
  · rw [copy, if_neg (ne 8 16 (by decide)), if_pos rfl]
  · rw [copy, if_pos rfl]

theorem copy_other (s : MachineState) (x y p : Word) (away : ∀ k, Lane k → p ≠ y+k) :
    copy s x y p = s.getMem p := by
  have h := away 0 (.inl rfl)
  rw [show y + (0 : Word) = y from BitVec.add_zero _] at h
  rw [copy, if_neg (away 16 (.inr (.inr rfl))), if_neg (away 8 (.inr (.inl rfl))), if_neg h]

/-- Each input word must survive the earlier stores of the iteration. -/
structure Safe (x y : Word) : Prop where
  read : ∀ k, Lane k → accessValid (x+k) 8 = true
  write : ∀ k, Lane k → accessValid (y+k) 8 = true
  apart : ∀ i j, Lane i → Lane j → x+i ≠ y+j

structure Turn (m : Mode) (s t : MachineState) : Prop where
  pc : t.pc = if t.getReg (countReg m) != 0 then loopPC m else endPC m
  src : t.getReg (srcReg m) = s.getReg (srcReg m) + 32
  dst : t.getReg (dstReg m) = s.getReg (dstReg m) + word (stride m)
  count : t.getReg (countReg m) = s.getReg (countReg m) + 0xffffffffffffffff
  regs : RegsPreserved (clobber m) s t
  mem : ∀ p, t.getMem p = copy s (s.getReg (srcReg m)) (s.getReg (dstReg m)) p

variable {s : MachineState} {m : Mode}

theorem turn (pc : s.pc = loopPC m) (safe : Safe (s.getReg (srcReg m)) (s.getReg (dstReg m))) :
    ∃ t, Steps image s 10 10 t ∧ Turn m s t := by
  have a : Lane 0 := .inl rfl
  have b : Lane 8 := .inr (.inl rfl)
  have c : Lane 16 := .inr (.inr rfl)

  cases m with
  | siblings =>
    refine ⟨_, symRun_sound sibling sibling_at s pc ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨safe.write _ c, safe.apart _ _ c a, safe.apart _ _ c b, safe.read _ c,
        safe.write _ b, safe.apart _ _ b a, safe.read _ b, safe.write _ a, safe.read _ a⟩
    · simp only [Result.toState_pc, Result.toState_getReg, sibling.res, countReg,
        RegFile.get, E.eval, BinOp.eval, CmpOp.eval, loopPC, endPC]
      rfl
    · rfl
    · rfl
    · rfl
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
    · intro p
      simp only [Result.toState_getMem, sibling.res, memEval, Addr.eval, E.eval, BinOp.eval,
        srcReg, dstReg, copy, BitVec.add_zero]
      rfl
  | labels =>
    refine ⟨_, symRun_sound row row_at s pc ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨safe.write _ c, safe.apart _ _ c a, safe.apart _ _ c b, safe.read _ c,
        safe.write _ b, safe.apart _ _ b a, safe.read _ b, safe.write _ a, safe.read _ a⟩
    · simp only [Result.toState_pc, Result.toState_getReg, row.res, countReg,
        RegFile.get, E.eval, BinOp.eval, CmpOp.eval, loopPC, endPC]
      rfl
    · rfl
    · rfl
    · rfl
    · intro r hr
      cases r <;> first | exact absurd hr (by decide) | rfl
    · intro p
      simp only [Result.toState_getMem, row.res, memEval, Addr.eval, E.eval, BinOp.eval,
        srcReg, dstReg, copy, BitVec.add_zero]
      rfl

#print axioms turn
end Alias29.U2752.Signer.Scan.Row2
