import SignLogRun2752

/-!
The five changed words of the redesign's sign image (`fs_owner_layout.assemble`): each is now
`j` to the log routine of `SignLogRun2752`. The jump changes no register and no memory.

* `0x13bc` → `logcheck` (`0x8c70`), where the installed signer branched to `restore_target`;
* `0x1f84` → `logbranch` (`0x8cd8`), where it jumped to `retry`;
* `0x71a0`, `0x7258`, `0x7310` → `logowner` (`0x8ce8`), where it jumped to `retry`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Log
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 20000

/-- The word at `a`. -/
def word (a : Word) := (image.code.drop ((a.toNat - 0x1000) / 4)).take 1

/-- A one-word jump, run symbolically. -/
theorem site {a b : Word} (code : CodeAt image a (word a))
    (ok : (symRun {} (word a) a 1).isSome = true)
    (dest : ((symRun {} (word a) a 1).get ok).pc = .c b)
    (one : ((symRun {} (word a) a 1).get ok).steps = 1 ∧
      ((symRun {} (word a) a 1).get ok).cycles = 1)
    (regs : ∀ r, ((symRun {} (word a) a 1).get ok).st.regs.get r = RegFile.init.get r)
    (mem : ((symRun {} (word a) a 1).get ok).st.mem = [])
    (obl : ((symRun {} (word a) a 1).get ok).st.obl = [])
    (s : MachineState) (hp : s.pc = a) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b ∧ (∀ r, t.getReg r = s.getReg r) ∧ t.mem = s.mem ∧
      (∀ x, t.getMem x = s.getMem x) := by
  have h := symRun_sound (Option.some_get ok).symm code s hp (by
    unfold Result.obligs; rw [obl]; trivial)
  rw [one.1, one.2] at h
  refine ⟨_, h, ?_, fun r => ?_, ?_, fun x => ?_⟩
  · rw [Result.toState_pc, dest]; rfl
  · rw [Result.toState_getReg, regs, RegFile.init_get_eval]
  · show memEval s _ = s.mem
    rw [mem]; rfl
  · rw [Result.toState_getMem, mem]; rfl

theorem to_check (s : MachineState) (hp : s.pc = 0x13bc#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x8c70#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) :=
  site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl ⟨rfl, rfl⟩
    (fun r => by cases r <;> rfl) rfl rfl s hp

theorem to_branch (s : MachineState) (hp : s.pc = 0x1f84#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x8cd8#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) :=
  site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl ⟨rfl, rfl⟩
    (fun r => by cases r <;> rfl) rfl rfl s hp

theorem to_owner₁ (s : MachineState) (hp : s.pc = 0x71a0#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x8ce8#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) :=
  site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl ⟨rfl, rfl⟩
    (fun r => by cases r <;> rfl) rfl rfl s hp

theorem to_owner₂ (s : MachineState) (hp : s.pc = 0x7258#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x8ce8#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) :=
  site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl ⟨rfl, rfl⟩
    (fun r => by cases r <;> rfl) rfl rfl s hp

theorem to_owner₃ (s : MachineState) (hp : s.pc = 0x7310#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x8ce8#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) :=
  site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl ⟨rfl, rfl⟩
    (fun r => by cases r <;> rfl) rfl rfl s hp

end Alias29.U2752.SignerLog.Log
