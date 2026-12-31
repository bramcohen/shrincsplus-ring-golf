import SignLogCapChildReached2752
import SignLogCapChildFinishDeep2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Held ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (Placed endAt)
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen decoded)
open OwnerMatched (request)

open Lazy (ScanData ScanSuffix count AtRow siteHeight Batch sameTag SavedIndex)
open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy renaming source → drawIndex, peer → peerIndex
open Heap (rowModulus)
open TopSeek (word)

variable {h : Height} {s t entry : MachineState} {i j n k : Nat}
  {c : Nat → Nat} {v : Nat → Nat → RowLabel} {x : RowLabel} {zs : List RowLabel}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue)
variable {us vs result rest : List RowLabel} {y : RowLabel} {g : Hash} {pos : Word}
  {l : OwnerOffer.Tree} {m : Nat}

open Uniform2752.GiveUp.LogRows.Orders (emitHalfStep_zero le_disc_emitHalfStep)
variable {lists : Nat → List RowLabel}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (Key)

theorem Ready.childReady (a : Ready h s t) (stack : s.getReg .x2 = 0x18d0)
    (pos : s.getReg .x11 = s.getMem 4320) : ChildReady t := by
  have copy := a.frame 4320 (by unfold OutsideTree; decide) (by unfold Beyond; decide)
  have packet := a.packet
  simp only [ports,Prod.mk.injEq] at packet
  exact ⟨a.stack.trans stack,a.seek.radix,packet.1,packet.2.1,packet.2.2.1,packet.2.2.2,
    a.posCopy.trans (pos.trans copy.symm),a.position.trans (pos.trans copy.symm)⟩

theorem Ready.flag (a : Ready h s t) (key : Key) :
    t.getMem (key.addr+56) = s.getMem (key.addr+56) := by
  have lo := key.slot.1
  have hi := key.slot.2.1
  have off : (56 : Word).toNat = 56 := rfl
  have addr : (key.addr+56).toNat = key.addr.toNat+56 := BitVec.toNat_add_of_lt (by omega)
  apply a.frame
  · refine ⟨?_,.inl (by omega),.inl (by omega)⟩
    intro eq
    rw [eq] at addr
    change 0x2008 = _ at addr
    omega
  · exact .inl (by omega)

theorem installedStart (pc : s.pc = h.entry) (stack : s.getReg .x2 = 0x18d0)
    (position : s.getReg .x11 = s.getMem 4320) (lists : Nat → List RowLabel)
    (v : Nat → Nat → RowLabel) :
    ∃ t, Steps SignerLog.image s (h.cost+390) (h.cost+390) t ∧
      t.pc = h.seek ∧ t.getReg .x4 = framePtr 1 ∧ t.getReg .x6 = 0x101040 ∧
      t.getReg .x7 = 0 ∧ t.getReg .x26 = 0 ∧ t.getReg .x3 = 0x100000 ∧
      t.getMem 0x2008 = s.getMem 4320 ∧ ChildReady t ∧ Frozen t t ∧
      Frames h t (fun _ => 0) v ∧
      (∀ j, 2 ≤ j → j < h.count → Paused h lists v t (fun _ => 0) j) ∧ Ready h s t := by
  obtain ⟨t,run,a⟩ := install pc
  exact ⟨t,run,a.seek.pc,a.seek.node,a.seek.root,a.seek.pass,a.seek.twin,a.seek.ctrl,
    a.posCopy.trans position,a.childReady stack position,fun _ _ => rfl,
    a.frames pc run,fun _ => a.paused,a⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
