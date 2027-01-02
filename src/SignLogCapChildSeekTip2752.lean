import SignLogCapChildTipEntry2752

namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Heap (endAt)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Signer.OwnerTip (read w)
variable {h : Height} {s t entry : MachineState} {j : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {l : OwnerOffer.Tree}

open Signer.OwnerMenu (requested Choices)
variable {g : Hash}

theorem Frames.tip (a : Frames h s c v) {xs : List RowLabel}
    (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = TopSeek.loc l.seek 65) (ptr : s.getReg .x4 = framePtr j)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK g entry s) (fr : Frozen entry s) (choices : Choices entry)
    (depthWord : entry.getMem 4376 = h.value)
    (tab : Menu.Table entry) (degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7)
    (ok : xs.Nodup) (live : c j < xs.length) (cap : xs.length ≤ (childLayout h).cap j)
    (labels : ∀ r (hr : r < xs.length), v j r = xs[r])
    (current : requested g entry s (frameNumber j) ((childLayout h).base j) (c j) = xs[c j]) :
    ∃ t k, k ≤ 7*c j+1722 ∧ Prefix SignerLog.image g ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = framePtr j ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = 0x101040 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Frames h t (bump c j) v ∧ ExtensionMemory s t (w ((childLayout h).slot j (c j))) := by
  have count : 2 ≤ h.count := by cases h <;> decide
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have lo : 2 ≤ j := by omega
  have room := lt_of_lt_of_le live cap
  have e := a.tipEntry leaf hi pc ptr room ready fr tab degree
  have limit : frameNumber j < 0x104000 := by unfold frameNumber; omega
  have act : (Signer.OwnerMenu.args s (frameNumber j) ((childLayout h).base j) (c j)).owner.toNat <
      2^(entry.getMem 4376).toNat := by
    have b := a.placed.cells j (by omega) hi
    change (w (read s (frameNumber j+40))).toNat < _
    rw [readFrame s j 40 small,(b.leaf leaf).2,Signer.OwnerTip.small (by omega),depthWord]
    change j - h.count < h.count
    omega
  obtain ⟨height,modEq⟩ := tipParams leaf hi
  obtain ⟨t,k,cost,run,next,rt,x4,x7,x6,x3,zero,ct,ft,ctrl,filled,last,first,writes⟩ :=
    a.filled.tip e lo limit rfl room ready mode fr choices act cache clear ok live labels height modEq current
  have node := x4.trans ptr
  have bound := ((childLayout h).range lo room).2.1
  have pos : (w ((childLayout h).slot j (c j))).toNat = (childLayout h).slot j (c j) := by
    rw [Signer.OwnerTip.w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have valid := (childLayout h).pool.entry _ ⟨j,c j,lo,room,pos⟩
  have window := a.placed.window lo hi
  refine ⟨t,k,cost,run,next,rt,node,x7,x6.trans root,x3,zero,ct,ft,ctrl,
    a.append lo hi room ptr valid writes ?_ ?_ filled,writes⟩
  · rw [node] at first
    exact first.trans window.baseEq.symm
  · rw [Heap.endAt,Heap.endAt,← readFrame t j 4 small,window.endEq]
    exact last
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (ExtensionMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout (bump)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen)
open Signer.OwnerTip (read w)
variable {h : Height} {s t entry : MachineState} {j : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {l : OwnerOffer.Tree}

open Signer.OwnerMenu (requested Choices)
variable {g : Hash}

open Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair (enter)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (readyStep frameSilent)
open TopSeek (Kept)

theorem Frames.kept (a : Frames h s c v) (same : Kept s t)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s) :
    Frames h t c v ∧ ChildReady t ∧ Frozen entry t ∧ CacheOK g entry t := by
  have fixed : Alias29.U2752.LogHeads.Bucket.Site.Fixed s t :=
    fun z _ => congrFun same.mem z
  have size : 2 < 2*h.count := by cases h <;> decide
  refine ⟨a.cursor (by decide : 2 ≤ 2) size (fun z _ => congrFun same.mem z),
    readyStep ready ?_ (fun z _ => congrFun same.mem z),
    fun z hz => (congrFun same.mem z).trans (fr z hz),
    (frameSilent (fixed.framePool ((childLayout h).used_pool c))).cache cache⟩
  exact fun r hr => same.regs _ (fun bad => hr (List.mem_cons_of_mem _ bad))

theorem Frames.seekTip (a : Frames h s c v) {xs : List RowLabel}
    (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0)
    (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK g entry s) (fr : Frozen entry s) (choices : Choices entry)
    (depthWord : entry.getMem 4376 = h.value)
    (tab : Menu.Table entry) (degree : ∀ k < 2, Signer.MenuMiss.degree entry k ≤ 7)
    (ok : xs.Nodup) (live : c j < xs.length) (cap : xs.length ≤ (childLayout h).cap j)
    (labels : ∀ r (hr : r < xs.length), v j r = xs[r])
    (current : requested g entry s (frameNumber j) ((childLayout h).base j) (c j) = xs[c j]) :
    ∃ t k, k ≤ 7*c j+1728 ∧ Prefix SignerLog.image g ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = framePtr j ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = 0x101040 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Frames h t (bump c j) v ∧ ExtensionMemory s t (w ((childLayout h).slot j (c j))) := by
  have size := (Heap.width h).2
  have count : 2 ≤ h.count := by cases h <;> decide
  have lo : 2 ≤ j := by omega
  have small : j < 128 := by omega
  have valid := (a.placed.window lo hi).room (lt_of_lt_of_le live cap)
  have no : TopSeek.root s = false := by
    rw [TopSeek.root,ptr,root]
    exact beq_eq_false_iff_ne.mpr (Lazy.frame_ne lo small)
  have free : TopSeek.full s = false := by
    rw [TopSeek.full,TopSeek.field,TopSeek.field,ptr,valid.resolve_left (by omega)]
    rfl
  have cell := a.placed.cells j (by omega) hi
  have tip : TopSeek.tip s = true := by
    rw [TopSeek.tip,TopSeek.field,ptr,(cell.leaf leaf).1]
    rfl
  obtain ⟨u,run,next,node,same⟩ := enter pc (by rw [ptr]; exact Lazy.frame_span small) no free
  rw [tip,if_pos rfl] at next
  obtain ⟨frames,ru,fu,cu⟩ := a.kept same ready fr cache
  have reply : requested g entry u (frameNumber j) ((childLayout h).base j) (c j) = xs[c j] := by
    simpa only [requested,Signer.OwnerMenu.args,Signer.OwnerTip.read,Menu.Physical.choice,
      MachineState.getWord32,MachineState.getByte,MachineState.getMem,same.mem] using current
  obtain ⟨t,k,cost,path,back,rt,here,md,r6,r3,flag,ct,ft,control,data,writes⟩ :=
    frames.tip leaf hi next (node.trans ptr) ((same.regs _ (by decide)).trans root)
      ((same.regs _ (by decide)).trans mode) ru ((same.regs _ (by decide)).trans clear)
      cu fu choices depthWord tab degree ok live cap labels reply
  refine ⟨t,_,?_,(run.sound g).1.trans path,back,rt,here,md,r6,
    r3.trans (same.regs _ (by decide)),flag,ct,ft,
    fun z hz => (control z hz).trans (congrFun same.mem z),data,?_⟩
  · omega
  · intro z low ne gap
    exact (writes z low (by rw [node]; exact ne) gap).trans (congrFun same.mem z)
end

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
