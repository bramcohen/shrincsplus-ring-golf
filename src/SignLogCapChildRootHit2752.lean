import SignLogCapChildDeepRequest2752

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

variable {D : Nat → Prop} {u : MachineState} {b : Nat → Nat}

/-- At the ordered pair, before executing the root-child hash. -/
structure RootHit (l : OwnerOffer.Tree) (h : Height) (g : Hash) (entry : MachineState)
    (lists : Nat → List RowLabel) (v : Nat → Nat → RowLabel)
    (j : Nat) (s : MachineState) (c : Nat → Nat) : Prop where
  run : Running h g entry lists v (suspend (fun _ => True) j) s c
  waiting : Waiting h lists v (fun _ => True) s (bump c j)
  pc : s.pc = TopSeek.loc l.seek 90
  ptr : s.getReg .x4 = framePtr j
  left : Held ((childLayout h).used c) s (remaining h j-1) (s.getReg .x17)
  right : Held ((childLayout h).used c) s (remaining h j-1) (s.getReg .x18)
  live : c j < (lists j).length
  reply : Alias29.U2752.LogHeads.Bucket.Site.ChildInsert.decoded (g (request s)) = (lists j)[c j]

theorem Running.rootHit (run : Running h g entry lists v (fun _ => True) s c)
    (a : Inputs h g entry lists v) (lo : 2 ≤ j) (near : j < 4)
    (pc : s.pc = l.seek) (ptr : s.getReg .x4 = framePtr j)
    (live : c j < (lists j).length) :
    ∃ t b r, Prefix SignerLog.image g ownerStop s t r ∧ RootHit l h g entry lists v j t b ∧
      Progress h j s t c b ∧ b j = c j ∧ spent h s c + r ≤ spent h t b + 40 := by
  have min : 4 ≤ h.count := by cases h <;> decide
  have hi : j < h.count := by omega
  have small : j < 128 := by omega
  have size := (Heap.width h).2
  have w : Demand (fun _ => True) j := ⟨fun _ _ => trivial,fun i low _ => by omega⟩
  have children : Children l h g entry lists v j :=
    fun i low high => a.request l (by omega) (by omega)
  obtain ⟨u,z,b,f,n,k,x,zs,y,rest,path,visit,prog,same,cost,hit⟩ :=
    run.find a children lo hi w pc ptr live
  have data := visit.here.data
  have state := visit.run
  have ask : b j < (lists j).length := by rw [same]; exact live
  obtain ⟨t,r,found,back,next,node,root,mode,clear,x3,ready,fr,cache,ctrl,frames,
      saved,left,right,reply,half,tail,batch,mem⟩ :=
    state.frames.hit lo hi state.root state.mode state.clear data.step
      data.drawnCount data.peerCount data.suffix visit.here.row rfl visit.here.batch
      (a.listsOK.join j lo hi) ask hit state.ready state.frozen state.cache state.position
  have keep (i : Nat) (_ : 2 ≤ i) (lt : i < h.count) (ne : i ≠ j) :=
    mem _ (cursorApart (by omega : i < 128) small ne).2
  have now := Paused.save (lists := lists) (c := b) lo saved data.drawnCount
    data.peerCount half tail batch
  have wait := state.paused.complete w keep (fun _ => now)
  have moved : Progress h j u t b b := Progress.cursorOnly small ctrl x3 mem
  have after := frames.tested lo hi saved data.peerCount tail.seen
  have price : spent h t b = spent h u b + 4*(r+1) := by
    refine spent_change lo (by omega) (fun _ _ => rfl) keep ?_
    simp only [costAt,if_pos hi,visit.tests,after]
    omega
  exact ⟨t,b,_,path.trans back,
    ⟨⟨frames,state.paused.cursor small mem,ready,fr,cache,root,mode,clear⟩,wait,next,node,
      left,right,ask,reply⟩,prog.trans moved,same,by omega⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
