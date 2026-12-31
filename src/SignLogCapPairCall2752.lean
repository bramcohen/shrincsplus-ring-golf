import SignLogCapPairHead2752
import SignLogStoreSite2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open LogHeads (Agree)
open LogHeads.StoreSite (headed_x4 headed_valid parent_bridge)
open TopHash (headed stored Space)
variable {l : Tree} {s w : MachineState}

def insertAddr (l : Tree) := l.seek + 528

def appending (l : Tree) (s : MachineState) :=
  (s.setReg .x1 (insertAddr l + 4)).setPC 0x3c54

theorem old_site (l : Tree) : CodeAt Signer.image (insertAddr l) [0x00026803] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The earlier image: load START and fall through. -/
def oldNext (l : Tree) (w : MachineState) : MachineState :=
  (w.setReg .x16 (LogHeads.Append.pointer w (w.getReg .x4))).setPC (insertAddr l + 4)

/-- The installed image: call the helper, which loads START below depth one and returns. -/
def newNext (l : Tree) (w : MachineState) : MachineState :=
  ((LogHeads.Append.loaded (appending l w)).setReg .x16
    (LogHeads.Append.pointer (appending l w) ((appending l w).getReg .x4))).setPC
    ((appending l w).getReg .x1 &&& ~~~1#64)

theorem step_old (pc : w.pc = insertAddr l) (valid : accessValid (w.getReg .x4) 4 = true) :
    Steps Signer.image w 1 1 (oldNext l w) := by
  refine LogHeads.Append.one (m := .load .wu .x16 .x4 0#64)
    (CodeAt.fetch_at (old_site l) 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
  rw [Micro.exec,BitVec.add_zero,LoadKind.width,if_pos valid,pc]
  rfl

theorem appending_x4 : (appending l w).getReg .x4 = w.getReg .x4 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]

theorem appending_x6 : (appending l w).getReg .x6 = w.getReg .x6 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_ne]

theorem appending_x1 : (appending l w).getReg .x1 = insertAddr l + 4 := by
  simp [appending,MachineState.getReg_setPC,MachineState.getReg_setReg_eq]

theorem parent_appending : LogHeads.Append.parent (appending l w) = LogHeads.Append.parent w := by
  unfold LogHeads.Append.parent
  rw [appending_x4]
  rfl

theorem agree (l : Tree) (w : MachineState) : Agree (oldNext l w) (newNext l w) := by
  refine ⟨rfl,?_,?_⟩
  · change (appending l w).getReg .x1 &&& ~~~1#64 = insertAddr l + 4
    rw [appending_x1]
    cases l <;> decide
  · intro r h1 h9
    by_cases h16 : r = .x16
    · subst h16
      simp only [newNext,oldNext,MachineState.getReg_setPC]
      rw [MachineState.getReg_setReg_eq (by decide),MachineState.getReg_setReg_eq (by decide),
        appending_x4]
      rfl
    · simp only [newNext,oldNext,LogHeads.Append.loaded,appending,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h16),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h9),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h1)]

def jalWord : Tree → BitVec 32
  | .four => 0xaacfc0ef
  | .five => 0xac9fb0ef
  | .six => 0xa64fb0ef

theorem jal_site (l : Tree) : CodeAt SignerLog.image (insertAddr l) [jalWord l] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem call_slice {w : MachineState} (pc : w.pc = insertAddr l) :
    Steps (slice (insertAddr l) [jalWord l]) w 1 1 (appending l w) := by
  have here : CodeAt (slice (insertAddr l) [jalWord l]) (insertAddr l) [jalWord l] :=
    slice_at (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide)
  cases l with
  | four =>
    refine LogHeads.Append.one (m := .jal .x1 (0x3c54 - insertAddr .four))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  | five =>
    refine LogHeads.Append.one (m := .jal .x1 (0x3c54 - insertAddr .five))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl
  | six =>
    refine LogHeads.Append.one (m := .jal .x1 (0x3c54 - insertAddr .six))
      (CodeAt.fetch_at here 0 _ rfl w (by rw [pc]; exact (BitVec.add_zero _).symm)) rfl rfl ?_
    rw [Micro.exec,pc]
    rfl

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
