import SignLogCapChildKeep2752
import SignLogCapChildFrameHit2752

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

theorem Frames.finishDeep (a : Frames h s c v) (deep : 4 ≤ j) (hi : j < h.count)
    (root : s.getReg .x6 = 0x101040) (mode : s.getReg .x7 = 0) (clear : s.getReg .x26 = 0)
    (step : (word s (framePtr j) 24).toNat = n)
    (draw : c (drawIndex j n) = n/2+1) (other : c (peerIndex j n) = count n)
    (suffix : ScanSuffix v j n k x zs) (atRow : AtRow (siteHeight l) s t j n k)
    (modEq : rowModulus (moduli h) 1 j = m) (batch : Batch m us vs (c j) n x zs)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take ((childLayout h).cap j)).map
      (joinValue g (joinHeader h.value.toNat j.log2 j) pos))
    (live : c j < result.length) (head : zs.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK g entry s)
    (position : s.getMem 0x2008 = pos)
    (choices : Signer.OwnerMenu.Choices entry) (ok : result.Nodup)
    (labels : ∀ q (hq : q < result.length), v j q = result[q]) :
    ∃ w r cost, r < zs.length ∧ cost ≤ 4*r+7*c j+77 ∧
      Prefix SignerLog.image g ownerStop t w cost ∧
      w.pc = TopSeek.loc l.seek 18 ∧ w.getReg .x4 = framePtr j ∧
      w.getReg .x6 = 0x101040 ∧ w.getReg .x7 = 0 ∧ w.getReg .x26 = 0 ∧ w.getReg .x3 = s.getReg .x3 ∧
      ChildReady w ∧ Frozen entry w ∧ CacheOK g entry w ∧ ControlMemory s w ∧
      Frames h w (bump c j) v ∧ SavedIndex (childLayout h) w j n (k+r+1) ∧
      emitHalfStep (sameTag m) us vs (c j+1) = n+1 ∧
      ScanSuffix v j n (k+r+1) x (zs.drop (r+1)) ∧
      (c j+1 < result.length → Batch m us vs (c j+1) n x (zs.drop (r+1))) ∧
      HeapKeep h c s w ∧
      (∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x103000 →
        z ≠ framePtr j → z ≠ framePtr j+24 → w.getMem z = s.getMem z) := by
  have lo : 2 ≤ j := by omega
  obtain ⟨u,r,hr,run,pc,node,rootU,modeU,clearU,x3u,ru,fu,cu,ctrl,frames,saved,
      left,right,reply,atStep,tail,next,mem⟩ :=
    a.hit lo hi root mode clear step draw other suffix atRow modEq batch eq live head
      ready fr cache position
  have cap : result.length ≤ (childLayout h).cap j := by
    rw [eq,List.length_map,List.length_take]
    exact min_le_left _ _
  have height : remaining h j = remaining h j - 1 + 1 := by
    have d := (innerDepth lo hi).1
    unfold remaining
    omega
  obtain ⟨w,cost,bound,path,returnPC,rwReady,here,md,rw6,x3w,flag,cw,fw,control,data,write⟩ :=
    frames.deep deep hi pc node rootU modeU ru clearU cu fu choices left right
      height ok live cap labels reply
  have posEq : (TopHash.slot u).toNat = (childLayout h).slot j (c j) :=
    (Heap.slot_eq node).trans (frames.placed.window lo (by omega)).endEq
  have valid := (childLayout h).pool.entry _ ⟨j,c j,lo,lt_of_lt_of_le live cap,posEq⟩
  have size := (Heap.width h).2
  refine ⟨w,r,_,hr,?_,run.trans path,returnPC,here,rw6,md,flag,x3w.trans x3u,rwReady,fw,cw,
    fun z hz => (control z hz).trans (ctrl z hz),data,
    saved.append (by omega) node valid write,atStep,tail,next,
    (HeapKeep.cursor (by omega) mem).trans
      (HeapKeep.append deep (by omega) node (lt_of_lt_of_le live cap) posEq write) (fun _ => le_rfl),?_⟩
  · omega
  · intro z low high ne gap
    exact (write.frames valid z (by omega) (by omega) (by rw [node]; exact ne)).trans (mem z gap)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
