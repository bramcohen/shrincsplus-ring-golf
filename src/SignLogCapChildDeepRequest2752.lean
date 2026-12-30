import SignLogCapChildFind2752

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

theorem Inputs.deepRequest (a : Inputs h g entry lists v)
    (children : Children l h g entry lists v j) (deep : 4 ≤ j) (hi : j < h.count) :
    Request l h g entry lists v j := by
  intro D s c w run pc ptr live
  have lo : 2 ≤ j := by omega
  have high : j < 2*h.count := by omega
  have size := (Heap.width h).2
  have small : j < 128 := by omega
  obtain ⟨u,z,b,f,n,k,x,zs,y,rest,path,visit,prog,same,cost,hit⟩ :=
    run.find a children lo hi w pc ptr live
  have data := visit.here.data
  have state := visit.run
  have ask : b j < (lists j).length := by rw [same]; exact live
  obtain ⟨t,r,q,found,limit,back,next,node,root,mode,clear,x3,ready,fr,cache,ctrl,
      frames,saved,half,tail,batch,heap,words⟩ :=
    state.frames.finishDeep deep hi state.root state.mode state.clear data.step
      data.drawnCount data.peerCount data.suffix visit.here.row rfl visit.here.batch
      (a.listsOK.join j lo hi) ask hit state.ready state.frozen state.cache state.position
      a.choices (a.listsOK.nodup j lo high) (a.listsOK.atIndex lo high)
  have keep (i : Nat) (ix : i < 128) (ne : i ≠ j) :
      t.getMem (framePtr i+24) = u.getMem (framePtr i+24) :=
    words _ (cursorBounds ix).1 (cursorBounds ix).2 (cursorApart ix small ne).1
      (cursorApart ix small ne).2
  have mem (i : Nat) (_ : 2 ≤ i) (lt : i < h.count) (ne : i ≠ j) :=
    keep i (by omega) ne
  have now := Paused.save (lists := lists) (c := b) lo saved data.drawnCount
    data.peerCount half tail batch
  have wait := state.paused.complete w mem (fun _ => now)
  have moved := Progress.complete (j := j) ctrl x3 heap (fun i lt => keep i (by omega) (by omega))
  have peer : bump b j (peerIndex j n) = count n := by
    have ne : peerIndex j n ≠ j := by unfold peerIndex; omega
    simpa only [bump,if_neg ne,Nat.add_zero] using data.peerCount
  have price := spent_join (c := b) deep hi visit.tests (frames.tested lo hi saved peer tail.seen) mem
  refine ⟨t,bump b j,_,path.trans back,
    ⟨⟨frames,wait,ready,fr,cache,root,mode,clear⟩,next,node,prog.trans moved,?_⟩,by omega⟩
  simp [bump,same]

theorem Inputs.request (a : Inputs h g entry lists v) (l : OwnerOffer.Tree)
    (deep : 4 ≤ j) (hi : j < 2*h.count) : Request l h g entry lists v j := by
  suffices aux : ∀ fuel : Nat, ∀ i, 4 ≤ i → i < 2*h.count → h.count ≤ i + fuel →
      Request l h g entry lists v i from @aux h.count j deep hi (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro i _ ix le
    exact fun w => a.leafRequest l (by omega) ix w
  | succ fuel ih =>
    intro i low ix le
    by_cases leaf : h.count ≤ i
    · exact fun w => a.leafRequest l leaf ix w
    · refine fun w => a.deepRequest ?_ low (by omega) w
      intro r rl rh
      exact fun w => ih r (by omega) (by omega) (by omega) w

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
