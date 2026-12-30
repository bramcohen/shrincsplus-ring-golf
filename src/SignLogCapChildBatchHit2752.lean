import SignLogCapChildFilterRun2752
import SignLogCapChildBatchNext2752
import SignLogCapChildFilterMiss2752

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

theorem AtRow.batchHit (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (batch : Batch m us vs p n x ys)
    (eq : result = ((disc (sameTag m) us vs (stopStep us vs)).take cap).map (joinValue h hdr pos))
    (live : p < result.length)
    (head : ys.filter (sameTag m x) = y :: rest)
    (pool : Pool P) (ready : ChildReady s) (fr : Frozen entry s) (cache : CacheOK h entry s)
    (header : s.getMem (framePtr j+32) = hdr) (position : s.getMem 0x2008 = pos)
    (draw : Held P s i (drawn s j n)) (active : Record s (drawn s j n) x)
    (peer : ∀ p (hp : p < ys.length), Held P s i (partner s j n (k+p)) ∧
      Record s (partner s j n (k+p)) ys[p]) :
    ∃ u r, r < ys.length ∧ (ys.drop (r+1)).filter (sameTag m x) = rest ∧
      Prefix SignerLog.image h ownerStop t u (4*r+22) ∧ u.pc = loc l.seek 90 ∧
      u.getReg .x4 = framePtr j ∧ word u (framePtr j) 24 = atByte n ∧
      word u (framePtr j) 28 = partner s j n (k+r+1) ∧
      ChildReady u ∧ Frozen entry u ∧ CacheOK h entry u ∧ ControlMemory s u ∧
      Held P u i (u.getReg .x17) ∧ Held P u i (u.getReg .x18) ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u ∧
      Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (h (OwnerMatched.request u)) =
        result[p] ∧ emitHalfStep (sameTag m) us vs (p+1) = n+1 ∧
      (p+1 < result.length → Batch m us vs (p+1) n x (ys.drop (r+1))) := by
  obtain ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,value⟩ :=
    a.filteredHit b h deep tags head pool ready fr cache header position draw active peer
  obtain ⟨atStep,next,_⟩ := batch.hit head eq live
  exact ⟨u,r,hr,tail,run,pc,node,step,cur,ru,fu,cu,ctrl,left,right,mem,regs,value.trans next.symm,
    atStep,fun more => batch.next head eq more tail⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
