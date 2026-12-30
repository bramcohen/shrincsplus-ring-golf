import SignLogHeadCalls2752

/-!
The lower append word `appendPC l` in the earlier signer and in the installed signer.

The earlier image (`Signer.image`) has `lwu x16, 0(x4)` there: the start of the active list is
loaded and the run falls through to `appendPC l + 4`. The installed image (`SignerLog.image`) has
`jal x1, 0x3c54` there instead. Below depth one (the parent of the active frame is not the root,
so `Append.parent w ≠ w.getReg .x6`), the helper reads the parent, loads the same start and
returns to `appendPC l + 4` (`LogHeads.Append.deeper`).

* `step_old`: one step in the earlier image, to `oldNext l w`.
* `step_new`: five steps in the installed image, to `newNext l w`.
* `Agree`: the two results have the same memory and pc and agree on every register except x1 and
  x9; in the installed run x1 is `appendPC l + 4` and x9 is the parent pointer.

So a run through this word in the installed image costs four more steps than in the earlier
image, and it additionally clobbers x1 and x9. No hypotheses beyond those of the theorems: the
parent test, the two access checks and the pc.
-/

namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {w : MachineState}

theorem old_site (l : Layer) : CodeAt Signer.image (appendPC l) [0x00026803] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The earlier image: load START and fall through. -/
def oldNext (l : Layer) (w : MachineState) : MachineState :=
  (w.setReg .x16 (Append.pointer w (w.getReg .x4))).setPC (appendPC l + 4)

/-- The installed image: call the helper, which loads START below depth one and returns. -/
def newNext (l : Layer) (w : MachineState) : MachineState :=
  ((Append.loaded (appending l w)).setReg .x16
    (Append.pointer (appending l w) ((appending l w).getReg .x4))).setPC
    ((appending l w).getReg .x1 &&& ~~~1#64)

theorem step_old (pc : w.pc = appendPC l) (valid : accessValid (w.getReg .x4) 4 = true) :
    Steps Signer.image w 1 1 (oldNext l w) := by
  refine Append.one (m := .load .wu .x16 .x4 0#64)
    (CodeAt.fetch_at (old_site l) 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  rw [Micro.exec,BitVec.add_zero,LoadKind.width,if_pos valid,pc]
  rfl

theorem appending_x4 : (appending l w).getReg .x4 = w.getReg .x4 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]

theorem appending_x6 : (appending l w).getReg .x6 = w.getReg .x6 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]

theorem appending_x1 : (appending l w).getReg .x1 = appendPC l + 4 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_eq]

theorem parent_appending : Append.parent (appending l w) = Append.parent w := by
  unfold Append.parent
  rw [appending_x4]
  rfl

theorem step_new (pc : w.pc = appendPC l) (v20 : accessValid (w.getReg .x4 + 20) 4 = true)
    (valid : accessValid (w.getReg .x4) 4 = true) (deep : Append.parent w ≠ w.getReg .x6) :
    Steps SignerLog.image w 5 5 (newNext l w) := by
  have d := Append.deeper (s := appending l w) Append.entrySite rfl
    (by rw [appending_x4]; exact v20) (by rw [appending_x4]; exact valid)
    (by rw [parent_appending,appending_x6]; exact deep)
  exact (append_call pc).trans d

/-- Same memory and pc; registers equal except x1 and x9. -/
structure Agree (u v : MachineState) : Prop where
  mem : v.mem = u.mem
  pc : v.pc = u.pc
  regs : ∀ r, r ≠ .x1 → r ≠ .x9 → v.getReg r = u.getReg r

theorem Agree.getMem {u v : MachineState} (a : Agree u v) (z : Word) : v.getMem z = u.getMem z := by
  unfold MachineState.getMem; rw [a.mem]

theorem agree (l : Layer) (w : MachineState) : Agree (oldNext l w) (newNext l w) := by
  refine ⟨rfl,?_,?_⟩
  · change (appending l w).getReg .x1 &&& ~~~1#64 = appendPC l + 4
    rw [appending_x1]
    cases l <;> decide
  · intro r h1 h9
    by_cases h16 : r = .x16
    · subst h16
      simp only [newNext,oldNext,MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_eq (by decide),MachineState.getReg_setReg_eq (by decide),
        appending_x4]
      rfl
    · simp only [newNext,oldNext,Append.loaded,appending,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h16),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

theorem newNext_x1 : (newNext l w).getReg .x1 = appendPC l + 4 := by
  simp only [newNext,Append.loaded,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ Reg.x16 Reg.x1 _ (by decide),
    MachineState.getReg_setReg_ne _ Reg.x9 Reg.x1 _ (by decide),appending_x1]

theorem newNext_x9 : (newNext l w).getReg .x9 = Append.parent w := by
  simp only [newNext,Append.loaded,MachineState.getReg_setPC,
    MachineState.getReg_setReg_ne _ Reg.x16 Reg.x9 _ (by decide),
    MachineState.getReg_setReg_eq (r := Reg.x9) (by decide),parent_appending]

theorem newNext_pc : (newNext l w).pc = appendPC l + 4 := by
  rw [(agree l w).pc]; rfl

end Alias29.U2752.LogHeads
