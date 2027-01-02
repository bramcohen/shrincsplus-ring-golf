import SignAttachedResult

/-! The link around each lower tree in generators/ht3_image_2752.py.
The shared tree stores the caller's return address before calling its own
subroutines. Its epilogue reloads that word and returns to the dispatcher. -/
namespace Alias29.U2752.Signer.Scan.Attached
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def epiloguePC : Layer → Word
  | .ht2 => 0x5418
  | .ht1 => 0x4914
  | .ht0 => 0x3e00

private theorem save_at (l : Layer) :
    CodeAt image (treePC l) [0x000b21b7, 0x0011b023] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem epilogue_at (l : Layer) :
    CodeAt image (epiloguePC l) [0x0001b083, 0x00008067] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Layer} {s : MachineState}

def savedLink (s : MachineState) (l : Layer) :=
  (((s.setReg .x1 (resultPC l)).setReg .x3 0xb2000).setMem 0xb2000 (resultPC l)).setPC
    (treePC l + 8)

/-- Includes the JAL into the lower tree and the first two instructions there. -/
theorem save (pc : s.pc = callPC l) : Steps image s 3 3 (savedLink s l) := by
  let u := (s.setReg .x1 (resultPC l)).setPC (treePC l)
  let v := (u.setReg .x3 0xb2000).setPC (treePC l + 4)
  have op : fetch image u = some (.base (.LUI .x3 0xb2)) := by
    have c := save_at l
    cases l <;> exact (CodeAt.fetch_at c 0 _ rfl u rfl).trans rfl
  have store : fetch image v = some (.base (.SD .x3 .x1 0)) :=
    (CodeAt.fetch_at (save_at l) 1 _ rfl v rfl).trans rfl
  have run : ordinaryStep v (.base (.SD .x3 .x1 0)) = some (savedLink s l) := by
    rw [classify_sound (m := .store .d .x3 .x1 0#64) rfl, Micro.exec, BitVec.add_zero,
      show v.getReg .x3 = 0xb2000 from rfl, StoreKind.width,
      if_pos (by decide : accessValid 0xb2000 8 = true)]
    change some ((v.setMem 0xb2000 (resultPC l)).setPC (treePC l + 4 + 4)) = _
    rw [BitVec.add_assoc]
    rfl
  exact (call pc).trans (.step op (show _ = some v from rfl) (.step store run (.refl _)))

theorem saved_frame (s : MachineState) (l : Layer) :
    (savedLink s l).getMem 0xb2000 = resultPC l ∧
    (∀ a, a ≠ 0xb2000 → (savedLink s l).getMem a = s.getMem a) ∧
    RegsPreserved [.x1,.x3] s (savedLink s l) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [savedLink, MachineState.getMem_setPC, MachineState.getMem_setMem_eq]
  · intro a ha
    rw [savedLink, MachineState.getMem_setPC, MachineState.getMem_setMem_ne ha]
    rfl
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

def returned (s : MachineState) (l : Layer) :=
  (s.setReg .x1 (resultPC l)).setPC (resultPC l)

/-- The incoming x1 can be arbitrary. Only x3 and the stored word are needed. -/
theorem epilogue (pc : s.pc = epiloguePC l) (base : s.getReg .x3 = 0xb2000)
    (link : s.getMem 0xb2000 = resultPC l) :
    Steps image s 2 2 (returned s l) := by
  let u := (s.setReg .x1 (resultPC l)).setPC (epiloguePC l + 4)
  have block := epilogue_at l
  have op : fetch image s = some (.base (.LD .x1 .x3 0)) := by
    cases l <;> exact (CodeAt.fetch_at block 0 _ rfl s pc).trans rfl
  have load : ordinaryStep s (.base (.LD .x1 .x3 0)) = some u := by
    rw [classify_sound (m := .load .d .x1 .x3 0#64) rfl, Micro.exec, BitVec.add_zero,
      base, LoadKind.width, if_pos (by decide : accessValid 0xb2000 8 = true),
      LoadKind.read, pc, link]
  have ret : fetch image u = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at block 1 _ rfl u rfl).trans rfl
  have jump : ordinaryStep u (.base (.JALR .x0 .x1 0)) = some (returned s l) := by
    rw [classify_sound (m := .jalr .x0 .x1 0#64) rfl, Micro.exec, BitVec.add_zero,
      show u.getReg .x1 = resultPC l from rfl,
      show resultPC l &&& ~~~1#64 = resultPC l by cases l <;> rfl]
    rfl
  exact .step op load (.step ret jump (.refl _))

/-- The two epilogue instructions followed by the complete result test. -/
theorem epilogue_dispatch (pc : s.pc = epiloguePC l) (base : s.getReg .x3 = 0xb2000)
    (link : s.getMem 0xb2000 = resultPC l) :
    Steps image s (2 + cost (s.getReg .x10)) (2 + cost (s.getReg .x10))
      (out (returned s l) (target l (s.getReg .x10))) :=
  (epilogue pc base link).trans (dispatch (l := l) rfl)

theorem epilogue_frame (s : MachineState) (l : Layer) (dest : Word) :
    let t := out (returned s l) dest
    t.mem = s.mem ∧ t.getReg .x1 = resultPC l ∧ t.getReg .x6 = 4 ∧
    RegsPreserved [.x1,.x6] s t := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

end Alias29.U2752.Signer.Scan.Attached
