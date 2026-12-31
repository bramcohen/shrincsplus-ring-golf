import SignLogCapChildSharedRows2752
import SignLogCapChildSharedMeta2752
import SignLogCapChildRingClear2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

open Alias29.U2752.SignerLog.Scan.TargetStages (sharedMetadata taggedMetadata RingFields)
open Stores.Owner.LogRows.ChoiceKeep (Above)
open Stores.Owner.LogRows.Installed (copiedFields)
open LogCharge (AtClear after_rows initial blocks_price aboveCopy)
attribute [local irreducible] price

theorem Descent.atReply (out : Descent h d k s t) (ok : Same h g) :
    RecordBound.Descent g d k s t :=
  ⟨out.run g ok,out.done,out.site,out.frame,out.keep,out.sibling,out.guard⟩

theorem sharedClear (p : Fin 4) (ok : Legal d s) (h : Hash) (pc : s.pc = 0x69cc)
    (state : s.getReg .x2 = 0x18d0) (ht : (s.getMem 4376).toNat = d)
    (lo : 4 ≤ d) (hi : d ≤ 6) (data : Caps s) :
    ∃ u, ∀ g, Same h g → ∃ t, Charge g s t (price d 44) 32853187 ∧
      AtClear d s t ∧ Above s t ∧ RingFields p t ∧ Row2.Output u t d := by
  obtain ⟨v,k,pre⟩ := sharedMetadata pc
  have r := (pre h).data
  have range := coverage ok hi data r
  obtain ⟨u,walk⟩ := descend h (taggedMetadata r) 44 (by decide) (initial r state ht lo hi)
    r.entry range (fun ne => False.elim (ne rfl))
  refine ⟨u,?_⟩
  intro g agree
  have fixed := walk.atReply agree
  have rows := fixed.run
  rw [blocks_price r data 44 le_rfl] at rows
  obtain ⟨t,run,clear,copy⟩ := after_rows g lo hi (pre g) rows fixed.done fixed.site fixed.frame
  exact ⟨t,run,clear,aboveCopy hi (pre g) fixed.frame copy,
    copiedFields (copyBounds p fixed) copy,copy⟩

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
