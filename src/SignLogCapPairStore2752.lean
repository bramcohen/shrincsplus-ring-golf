import SignLogCapPairHead2752
import SignLogStoreSite2752

namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open LogHeads (Agree)
variable {l : Tree} {s w : MachineState}

def insertAddr (l : Tree) := l.seek + 528

def appending (l : Tree) (s : MachineState) :=
  (s.setReg .x1 (insertAddr l + 4)).setPC 0x3c54

theorem old_site (l : Tree) : CodeAt Signer.image (insertAddr l) [0x00026803] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl


def oldNext (l : Tree) (w : MachineState) : MachineState :=
  (w.setReg .x16 (LogHeads.Append.pointer w (w.getReg .x4))).setPC (insertAddr l + 4)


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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (ownerStop)
open LogHeads (Agree)
open LogHeads.StoreSite (headed_x4 headed_valid parent_bridge)
open TopHash (headed stored Space)
variable {l : Tree} {s w : MachineState}

theorem storeHeadOld (l : Tree) : CodeAt Signer.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem storeHeadNew (l : Tree) : CodeAt SignerLog.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem append_at (l : Tree) : codeBase l + 304 = insertAddr l := by
  cases l <;> decide


theorem stored_eq (space : Space s) (pc : s.pc = codeBase l + 236) :
    oldNext l (headed s (codeBase l)) = stored s (codeBase l) := by
  have hp : (headed s (codeBase l)).pc = insertAddr l := (TopHash.headed_pc _ _).trans (append_at l)
  exact Steps.det ((space.head (storeHeadOld l) pc).trans (step_old hp (headed_valid space _)))
    (space.steps_shared (site l).pair pc)


theorem store_plain (space : Space s) (pc : s.pc = codeBase l + 236)
    (deep : TopHash.parent s ≠ s.getReg .x6) :
    Steps SignerLog.image s 22 37 (newNext l (headed s (codeBase l))) ∧
      Quiet SignerLog.image (ownerStop) s
        (newNext l (headed s (codeBase l))) 22 ∧
      Agree (stored s (codeBase l)) (newNext l (headed s (codeBase l))) := by
  have hp : (headed s (codeBase l)).pc = insertAddr l := (TopHash.headed_pc _ _).trans (append_at l)
  have small : MEMORY_BYTES < 2^64 := by decide
  have hi := space.nodeFrame.hi
  let w := headed s (codeBase l)
  have v20 : accessValid ((appending l w).getReg .x4 + 20) 4 = true := by
    rw [appending_x4,headed_x4]
    exact space.nodeFrame.valid 20 4 (by decide) (by decide) (by decide)
  have v4 : accessValid ((appending l w).getReg .x4) 4 = true := by
    rw [appending_x4]; exact headed_valid space _
  have deep' : LogHeads.Append.parent (appending l w) ≠ (appending l w).getReg .x6 := by
    rw [parent_appending,appending_x6]
    rw [parent_bridge _ (by rw [headed_x4]; exact space.nodeFrame.align)
      (by rw [headed_x4]; omega)]
    have pe : TopHash.parent w = TopHash.parent s := by
      unfold TopHash.parent
      rw [headed_x4,TopHash.headed_mem space _ 16 (by decide)]
    rw [pe,TopHash.headed_regs s _ .x6 (by decide)]
    exact deep
  have c1 : ∀ u : MachineState, (codeBase l + 236).toNat ≤ u.pc.toNat →
      u.pc.toNat < (codeBase l + 236).toNat + 4 * ((TopHash.code.drop 59).take 17).length →
      ¬ ownerStop u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c2 : ∀ u : MachineState, (insertAddr l).toNat ≤ u.pc.toNat →
      u.pc.toNat < (insertAddr l).toNat + 4 * [jalWord l].length →
      ¬ ownerStop u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have c3 : ∀ u : MachineState, (0x3c54 : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x3c54 : Word).toNat + 4 * LogHeads.Append.entryWords.length →
      ¬ ownerStop u := by
    intro u lo hi
    have band := And.intro lo hi
    rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  have r1 := slice_run (storeHeadNew l) c1 (space.head (slice_at (by cases l <;> decide)
    (by cases l <;> decide) (by cases l <;> decide)) pc)
  have r2 := slice_run (jal_site l) c2 (call_slice hp)
  have r3 := slice_run LogHeads.Append.entrySite c3 (LogHeads.Append.deeper (s := appending l w)
    (slice_at (by decide) (by decide) (by decide)) rfl v20 v4 deep')
  refine ⟨(r1.1.trans r2.1).trans r3.1,LogHeads.StoreSite.Quiet.join (LogHeads.StoreSite.Quiet.join r1.2 r2.2) r3.2,?_⟩
  rw [← stored_eq space pc]
  exact agree l _
end

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
