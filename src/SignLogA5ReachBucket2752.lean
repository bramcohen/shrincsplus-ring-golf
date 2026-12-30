import SignLogA5ReachOffer2752

/-! One physical bucket turn, including callback continuations. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Drawn)
open Stores.Owner.LogRows (off_frames)
open Attached.Route (height)
open Cache (Slot)
open Reserve (rank heapBlocks)
open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {x : Paid} {h : Height} {s a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {n : ℕ} {q : Word}

open Alias29.U2752.LogCap.OwnerPass (Ready creditResume slots)
open Stores.OwnerOffer (Tree count Pair regs)
open Stores.OwnerOffer.Callback (Done Resume)
variable {u i : MachineState} {p : Word} {xs : List Word} {l : Tree} {answer : BitVec 256}

theorem nonempty (eq : h = height x.p) (select : OnSelected x a)
    (held : Held a a s s) (fr : frame x s)
    (bucket : RootBucket x h A c L s s n) (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s s (p::xs) q) (live : Evidence A c L s s (p::xs)) :
    minimal x h a s c (rank A c L s 1 + 18) := by
  obtain ⟨u,run,scan⟩ := scanOnce x.h x.p st
  obtain ⟨bill,stable,ready⟩ := atPair (x := x) held st scan
  obtain ⟨fv,num,pads⟩ := stableFrame fr stable ready.sp
  have keep := held.quiet stable.quiet stable.quiet
  have pos := ready.positive
  let b := heapBlocks h s c
  let o := rank A c L s 1 + 39 + 40*(slots s-1) + 39*b
  obtain ⟨r,owner,link⟩ := physicalCaller (rootTree h)
  refine ⟨atOffer h u,0,19,run.trans bill,.inr ⟨fv,num,pads,b,o,by unfold b; omega,
    by unfold ordinary o b; omega,.inr ⟨rootTree h,r,ready,owner,link,?_⟩⟩⟩
  intro i done
  constructor
  · intro go
    obtain ⟨after,spent⟩ := afterResume keep ready done go
    have pending := suspended bucket small draw st live scan done go
    exact ⟨after,_,_,.resume pending,le_rfl,by unfold ordinary o b; omega⟩
  · intro hit
    have reads := (live.hit (x := x) eq st scan).1
    have tree : rootTree h = x.caller := by rw [eq]; exact x.rootTree_eq
    rw [tree] at done
    exact select keep ⟨ready.pair,reads.links,reads.menu,reads.small,reads.bounds,done,hit⟩

theorem bucketTurn (eq : h = height x.p) (select : OnSelected x a) : Bucket x h a := by
  intro A c L s n held fr state small draw
  obtain ⟨ys,q,st,live⟩ := state.start
  cases ys with
  | nil => exact emptyBucket eq held fr state small draw st live
  | cons p xs => exact nonempty eq select held fr state small draw st live

theorem fromTip (eq : h = height x.p) (select : OnSelected x a) (tip : OnTip x h a) :
    Remaining x h a :=
  fromBucket eq tip (bucketTurn eq select)

#print axioms nonempty
#print axioms bucketTurn
#print axioms fromTip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
