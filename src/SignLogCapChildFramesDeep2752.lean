import SignLogCapChildFrames2752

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

variable {h : Height} {s t entry : MachineState} {j i : Nat} {v : Nat → Nat → RowLabel}
  {c : Nat → Nat} {g : Hash} {l : OwnerOffer.Tree}

theorem Frames.deep (a : Frames h s c v) {xs : List RowLabel}
    (lo : 4 ≤ j) (hi : j < h.count) (pc : s.pc = TopSeek.loc l.seek 90)
    (ptr : s.getReg .x4 = framePtr j) (root : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (ready : ChildReady s) (clear : s.getReg .x26 = 0)
    (cache : CacheOK g entry s) (fr : Frozen entry s) (choices : Signer.OwnerMenu.Choices entry)
    (left : Held ((childLayout h).used c) s i (s.getReg .x17))
    (right : Held ((childLayout h).used c) s i (s.getReg .x18))
    (height : remaining h j = i+1) (ok : xs.Nodup) (live : c j < xs.length)
    (cap : xs.length ≤ (childLayout h).cap j)
    (labels : ∀ r (hr : r < xs.length), v j r = xs[r])
    (current : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (g (request s)) = xs[c j]) :
    ∃ t k, k ≤ 7*c j+55 ∧ Prefix SignerLog.image g ownerStop s t k ∧
      t.pc = TopSeek.loc l.seek 18 ∧ ChildReady t ∧ t.getReg .x4 = framePtr j ∧
      t.getReg .x7 = 0 ∧ t.getReg .x6 = 0x101040 ∧ t.getReg .x3 = s.getReg .x3 ∧
      t.getReg .x26 = 0 ∧ CacheOK g entry t ∧ Frozen entry t ∧ ControlMemory s t ∧
      Frames h t (bump c j) v ∧ ExtensionMemory s t (TopHash.slot s) := by
  have low : 2 ≤ j := by omega
  have high : j < 2*h.count := by omega
  have size := (Heap.width h).2
  have room := lt_of_lt_of_le live cap
  have pair := pairFromHeld low (by omega) ptr root ready left right
  have tab := a.fields.table a.placed low hi ptr room
  have cell := a.placed.cells j (by omega) high
  obtain ⟨installed,base⟩ := cell.installedNode low high ptr root
  have start := base.trans (a.placed.bases j low high)
  obtain ⟨t,k,cost,run,next,rt,x4,x7,x6,x3,zero,ct,ft,ctrl,filled,first,last,_,_,writes⟩ :=
    a.filled.deep pc pair tab installed lo start rfl room mode ready clear cache fr choices
      left right ok live labels height rfl (a.fields.member j low high) current
  have node := x4.trans ptr
  have pos : (TopHash.slot s).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq ptr).trans (a.placed.window low high).endEq
  have valid := (childLayout h).pool.entry _ ⟨j,c j,low,room,pos⟩
  refine ⟨t,k,cost,run,next,rt,node,x7,x6.trans root,x3,zero,ct,ft,ctrl,
    a.append low high room ptr valid writes ?_ ?_ filled,writes⟩
  · rw [TopHash.start,TopHash.start,node,ptr] at first
    exact first
  · rw [← Heap.slot_eq node,← Heap.slot_eq ptr]
    exact last

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
