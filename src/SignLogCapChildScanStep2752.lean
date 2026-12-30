import SignLogCapChildScanData2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

open ShrincsGolfCandidate.Match (disc)
open Uniform2752.GiveUp.LogRows.Orders (stopStep emitHalfStep)
variable {us vs result : List RowLabel} {cap p : Nat}

variable {H : Nat} {L : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.Layout H} {occ depth modulus : Nat → Nat}
  {values : Nat → Nat → RowLabel}

theorem ScanData.hit (b : ScanData L occ depth modulus values s j n k m i x ys)
    (a : AtRow (siteHeight l) s t j n k) (h : Hash)
    (batch : Batch m us vs p n x ys)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take cap).map (joinValue h hdr pos))
    (live : p < result.length)
    (head : ys.filter (sameTag m x) = y :: rest)
    (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held (L.used occ) u i (u.getReg .x17) ∧ Held (L.used occ) u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        result[p] ∧ emitHalfStep (sameTag m) us vs (p+1) = n+1 ∧
      L.Filled occ depth modulus values u ∧
      ScanSuffix values j n (k+r+1) x (ys.drop (r+1)) ∧
      (p+1 < result.length → Batch m us vs (p+1) n x (ys.drop (r+1))) := by
  obtain ⟨tags,draw,active,other⟩ := b.inputs
  obtain ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,next⟩ :=
    a.batchHit b.row h b.low tags batch eq live head (L.used_pool occ)
      ready fr cache header position draw active other
  exact ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,reply,atStep,
    b.move mem,b.suffix.advance hr,next⟩

theorem ScanData.miss (b : ScanData L occ depth modulus values s j n k m i x ys)
    (a : AtRow (siteHeight l) s t j n k) (h : Hash)
    (batch : Batch m us vs p n x ys)
    (empty : ys.filter (sameTag m x) = [])
    (parent : L.Window s j p) (room : p < L.cap j)
    (left : LabelList values (2*j) us) (right : LabelList values (2*j+1) vs) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (source j (n+1)) ∧
      word u (framePtr j) 24 = atByte (n+1) ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧ L.Filled occ depth modulus values u ∧
      ∃ x' zs, Batch m us vs p (n+1) x' zs ∧ ScanSuffix values j (n+1) 0 x' zs := by
  obtain ⟨u,run,pc,node,step,cur,mem,regs⟩ :=
    a.filteredMiss b.row h b.low b.inputs.1 empty (parent.room room)
  exact ⟨u,run,pc,node,step,cur,mem,regs,b.move mem,
    ScanSuffix.fresh left right batch.live batch.prior (batch.advance empty)⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
