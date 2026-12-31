import SignLogCapPairCall2752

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

theorem storeHeadOld (l : Tree) : CodeAt Signer.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem storeHeadNew (l : Tree) : CodeAt SignerLog.image (codeBase l + 236) ((TopHash.code.drop 59).take 17) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem append_at (l : Tree) : codeBase l + 304 = insertAddr l := by
  cases l <;> decide

/-- The earlier image: the 18-word store is the 17-word head and the append-word load. -/
theorem stored_eq (space : Space s) (pc : s.pc = codeBase l + 236) :
    oldNext l (headed s (codeBase l)) = stored s (codeBase l) := by
  have hp : (headed s (codeBase l)).pc = insertAddr l := (TopHash.headed_pc _ _).trans (append_at l)
  exact Steps.det ((space.head (storeHeadOld l) pc).trans (step_old hp (headed_valid space _)))
    (space.steps_shared (site l).pair pc)

/-- The complete installed store below depth one. -/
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

end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
