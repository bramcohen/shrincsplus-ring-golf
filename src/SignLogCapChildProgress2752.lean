import SignLogCapChildWaiting2752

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

variable {D : Nat → Prop} {u : MachineState} {b d : Nat → Nat}

structure Running (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (s : MachineState) (c : Nat → Nat) : Prop where
  frames : Frames h s c v
  paused : Waiting h lists v D s c
  ready : ChildReady s
  frozen : Frozen entry s
  cache : CacheOK g entry s
  root : s.getReg .x6 = 0x101040
  mode : s.getReg .x7 = 0
  clear : s.getReg .x26 = 0

structure Inputs (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel) : Prop where
  listsOK : Successful h g entry (entry.getMem 4320) lists v
  choices : Signer.OwnerMenu.Choices entry
  depth : entry.getMem 4376 = h.value
  table : Menu.Table entry
  degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7

structure Progress (h : Height) (j : Nat) (s t : MachineState) (c b : Nat → Nat) : Prop where
  ctrl : ControlMemory s t
  x3 : t.getReg .x3 = s.getReg .x3
  heap : HeapKeep h c s t
  inc : ∀ i, c i ≤ b i
  prior : ∀ i, i < 2*j → i ≠ j → b i = c i
  cursor : ∀ i, i < j → t.getMem (framePtr i+24) = s.getMem (framePtr i+24)

theorem Progress.trans (a : Progress h j s t c b) (w : Progress h j t u b d) :
    Progress h j s u c d :=
  ⟨fun z hz => (w.ctrl z hz).trans (a.ctrl z hz),w.x3.trans a.x3,a.heap.trans w.heap a.inc,
    fun i => (a.inc i).trans (w.inc i),
    fun i hi ne => (w.prior i hi ne).trans (a.prior i hi ne),
    fun i hi => (w.cursor i hi).trans (a.cursor i hi)⟩

theorem Progress.parent (a : Progress h i s t c b) (lo : 2*j ≤ i) :
    Progress h j s t c b :=
  ⟨a.ctrl,a.x3,a.heap,a.inc,fun k hk _ => a.prior k (by omega) (by omega),
    fun k hk => a.cursor k (by omega)⟩

theorem Progress.cursorOnly (jx : j < 128) (ctrl : ControlMemory s t)
    (x3 : t.getReg .x3 = s.getReg .x3)
    (mem : ∀ z, z ≠ framePtr j+24 → t.getMem z = s.getMem z) :
    Progress h j s t c c :=
  ⟨ctrl,x3,HeapKeep.cursor jx mem,fun _ => le_rfl,fun _ _ _ => rfl,
    fun i hi => mem _ (cursorApart (by omega : i < 128) jx (by omega)).2⟩

theorem Progress.complete (ctrl : ControlMemory s t)
    (x3 : t.getReg .x3 = s.getReg .x3) (heap : HeapKeep h c s t)
    (mem : ∀ i, i < j → t.getMem (framePtr i+24) = s.getMem (framePtr i+24)) :
    Progress h j s t c (bump c j) :=
  ⟨ctrl,x3,heap,fun _ => Nat.le_add_right _ _,fun _ _ ne => by simp [bump,ne],mem⟩

theorem Running.position (a : Running h g entry lists v D s c) :
    s.getMem 0x2008 = entry.getMem 4320 :=
  a.ready.packet.trans (a.frozen 4320 (.inl (by decide)))

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
