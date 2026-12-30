import SignLogCapChildTipEntry2752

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

open Signer.OwnerTip (read w)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (tipSite)
open TopSeek (word)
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

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
