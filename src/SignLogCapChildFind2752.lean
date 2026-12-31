import SignLogCapChildExhaust2752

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

theorem Progress.unchanged (same : TopSeek.Kept s t) (small : j < 128) :
    Progress h j s t c c ∧ spent h s c = spent h t c := by
  refine ⟨Progress.cursorOnly small (fun z _ => congrFun same.mem z)
    (same.regs _ (by decide)) (fun z _ => congrFun same.mem z),?_⟩
  unfold spent
  apply Finset.sum_congr rfl
  intro i _
  simp only [costAt,tested_same (h := h)
    (show t.getMem (framePtr i+24) = s.getMem (framePtr i+24) from congrFun same.mem _)]

theorem Visiting.finish (visit : Visiting l h g entry lists v D j s t c n k x zs)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (live : c j < (lists j).length) :
    MatchRow l h g entry lists v D j s t c 0 :=
  visit.find a children lo hi w live _ (Nat.le_add_left _ _)

theorem Running.find (run : Running h g entry lists v D s c)
    (a : Inputs h g entry lists v) (children : Children l h g entry lists v j)
    (lo : 2 ≤ j) (hi : j < h.count) (w : Demand D j)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (live : c j < (lists j).length) :
    MatchRow l h g entry lists v D j s s c 18 := by
  have small : j < 128 := by have := (Heap.width h).2; omega
  have paused := run.paused j lo hi (w.below j le_rfl)
  rcases run.frames.resume lo hi run.root run.mode run.clear pc ptr paused
    (a.listsOK.join j lo hi) live (a.listsOK.labels _ (by omega) (by omega))
    (a.listsOK.labels _ (by omega) (by omega)) run.ready run.frozen run.cache with
    ⟨t,x,zs,path,next,node,root,mode,clear,ready,fr,cache,frames,keep,_,draw,peer,step,zero,batch,suffix⟩|
    ⟨t,n,k,x,zs,path,row,step,draw,peer,batch,suffix,saved⟩
  · have state : Running h g entry lists v (suspend D j) t c :=
      ⟨frames,(run.paused.hide j).same (fun i _ _ _ => congrFun keep.mem _),ready,fr,cache,root,mode,clear⟩
    obtain ⟨u,z,b,r,back,visit,prog,same,cost⟩ :=
      children.draw (n := 0) lo hi w state next (by simpa [drawIndex] using node) step zero
        (by simpa [drawIndex] using draw) (by simpa [peerIndex,count] using peer) batch suffix
    obtain ⟨p,q,d,f,n,k,x',zs',y,rest,walk,last,moved,eq,price,hit⟩ :=
      visit.finish a children lo hi w (by rw [same]; exact live)
    obtain ⟨first,free⟩ := Progress.unchanged (h := h) (c := c) keep small
    exact ⟨p,q,d,_,n,k,x',zs',y,rest,(path.trans back).trans walk,last,
      (first.trans prog).trans moved,eq.trans same,by omega,hit⟩
  · have state : Running h g entry lists v (suspend D j) s c :=
      ⟨run.frames,run.paused.hide j,run.ready,run.frozen,run.cache,run.root,run.mode,run.clear⟩
    have visit : Visiting l h g entry lists v D j s t c n k x zs :=
      ⟨state,⟨run.frames,row,run.frames.scanData lo hi run.root run.mode step draw peer suffix,batch⟩,
        run.frames.tested lo hi saved peer suffix.seen⟩
    obtain ⟨p,q,d,f,n',k',x',zs',y,rest,walk,last,moved,eq,price,hit⟩ :=
      visit.finish a children lo hi w live
    exact ⟨p,q,d,_,n',k',x',zs',y,rest,path.trans walk,last,moved,eq,by omega,hit⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
