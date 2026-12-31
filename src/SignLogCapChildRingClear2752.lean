import SignLogCapChildChoiceClear2752
import SignLogCapChildRingCoverage2752
import SignLogCapChildRingCopy2752
import SignLogCapChildChoiceHeads2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.LogCharge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.SignerLog.Scan.TargetStages (Metadata metadata_run)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] price

open Stores.Owner.LogRows.ChoiceKeep (Above)

variable {s v u t : MachineState} {h : Hash} {d k : ℕ}

open Stores.Owner.LogRows.Installed (copiedFields)
open Alias29.U2752.SignerLog.Scan.TargetStages (RingFields)

theorem boundedClear (p : Fin 4) (ok : RecordBound.Legal d s) (h : Hash) (pc : s.pc = 0x69cc) (state : s.getReg .x2 = 0x18d0)
    (ht : (s.getMem 4376).toNat = d) (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ t, Charge h s t (price d 44) 32853187 ∧ AtClear d s t ∧ Above s t ∧ RingFields p t := by
  obtain ⟨v,k,pre⟩ := metadata_run pc h
  have r := pre.data
  have range := RecordBound.coverage ok hi data r
  obtain ⟨u,walk⟩ := RecordBound.descend h 44 (by decide) (initial r state ht lo hi)
    r.entry range (fun ne => False.elim (ne rfl))
  have rows := walk.run
  rw [blocks_price r data 44 le_rfl] at rows
  obtain ⟨t,run,clear,copy⟩ := after_rows h lo hi pre rows walk.done walk.site walk.frame
  exact ⟨t,run,clear,aboveCopy hi pre walk.frame copy,
    copiedFields (RecordBound.copyBounds p walk) copy⟩

end Alias29.U2752.Signer.Scan.RingRows.LogCharge
