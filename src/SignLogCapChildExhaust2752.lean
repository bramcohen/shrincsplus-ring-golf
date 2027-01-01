import SignLogCapChildDraw2752
import SignLogCapChildFrameMiss2752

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

theorem Visiting.next (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) (empty : zs.filter (sameTag (rowTag h j) x) = []) :
    ∃ u z b r y ys, Prefix SignerLog.image g ownerStop t z r ∧
      Visiting l h g entry lists v D j u z b (n+1) 0 y ys ∧
      Progress h j s u c b ∧ b j = c j ∧ spent h s c + r ≤ spent h u b := by
  have run := visit.run
  have data := visit.here.data
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  have room := live.trans_le (a.listsOK.cap j lo (by omega))
  obtain ⟨u,path,pc,ptr,root,mode,clear,x3,ready,fr,cache,ctrl,frames,step,zero,
      mem,draw,other,y,ys,batch,suffix⟩ :=
    run.frames.miss lo hi run.root run.mode run.clear data.step data.drawnCount data.peerCount
      data.suffix visit.here.row rfl visit.here.batch empty room (a.listsOK.labels _ (by omega) (by omega))
      (a.listsOK.labels _ (by omega) (by omega)) run.ready run.frozen run.cache
  have state : Running h g entry lists v (suspend D j) u c :=
    ⟨frames,run.paused.cursor small mem,ready,fr,cache,root,mode,clear⟩
  obtain ⟨p,z,b,r,back,next,prog,same,cost⟩ :=
    children.draw lo hi w state pc ptr step zero draw other batch suffix
  have before : Progress h j s u c c := Progress.cursorOnly small ctrl x3 mem
  have price := spent_miss (c := c) lo hi visit.tests data.suffix.seen step zero mem
  exact ⟨p,z,b,_,y,ys,path.trans back,next,before.trans prog,same,by omega⟩

def MatchRow (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (D : Nat → Prop) (j : Nat) (s t : MachineState) (c : Nat → Nat) (extra : Nat) :=
  ∃ u z b r n k x zs y rest, Prefix SignerLog.image g ownerStop t z r ∧
    Visiting l h g entry lists v D j u z b n k x zs ∧
    Progress h j s u c b ∧ b j = c j ∧ spent h s c + r ≤ spent h u b + extra ∧
    zs.filter (sameTag (rowTag h j) x) = y :: rest

theorem Visiting.find (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) (fuel : Nat)
    (bound : emitHalfStep (sameTag (rowTag h j)) (lists (2*j)) (lists (2*j+1)) (c j+1) ≤ n+fuel) :
    MatchRow l h g entry lists v D j s t c 0 := by
  induction fuel generalizing n k x zs s t c with
  | zero =>
    have := visit.here.batch.active
    omega
  | succ fuel ih =>
    cases head : zs.filter (sameTag (rowTag h j) x) with
    | nil =>
      obtain ⟨u,z,b,r,y,ys,path,next,prog,same,cost⟩ :=
        visit.next a children lo hi w live head
      obtain ⟨p,q,d,f,m,k',x',zs',y',rest',back,last,moved,eq,price,hit⟩ :=
        ih next (by rw [same]; exact live) (by rw [same]; omega)
      exact ⟨p,q,d,_,m,k',x',zs',y',rest',path.trans back,last,prog.trans moved,
        eq.trans same,by omega,hit⟩
    | cons y rest =>
      have small : j < 128 := by have := (Heap.width h).2; omega
      have prog : Progress h j s s c c :=
        Progress.cursorOnly small (fun _ _ => rfl) rfl (fun _ _ => rfl)
      exact ⟨s,t,c,0,n,k,x,zs,y,rest,.refl,visit,prog,rfl,le_rfl,head⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
