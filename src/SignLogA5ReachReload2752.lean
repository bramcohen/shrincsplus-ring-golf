import SignLogA5ReachEmpty2752

/-! Recover the charged reload on the unvisited suffix. See A5Reach2752.md. -/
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

open Stores.Owner.LogRows (OffCursor scanning)
open Stores.OwnerOffer.Callback (Resume)
variable {u i : MachineState} {p : Word} {xs : List Word}

theorem reloadBill (st : BucketState h c s s (p::xs) q)
    (scan : RootScan x.h x.p h c s s u u (p::xs) q)
    (dl : answered x h u i) (gl : Resume (rootTree h) (atOffer h u) i) :
    Charge x.h i (reload h i) 0 19 := by
  have root := st.left.caller.scan.root
  have off : OffCursor s u ∧ OffCursor s u := scan.out.off root
  obtain ⟨_,_,lu,rv⟩ := scan.out.next p xs rfl
  have lmem : u.mem = (s.setWord32 0x10105c ((p+28).truncate 32)).mem := by
    have addr : LogHeads.Scan.cur (scanning h s) = 0x10105c := by
      change s.getReg .x4 + 28 = _
      rw [root]; rfl
    rw [addr] at lu
    exact lu
  obtain ⟨lp,rp,lc,rc⟩ := scan.tail p xs rfl
  have entry := (st.live p (by simp)).entry st.inv.left
  have used : ∀ y ∈ xs, Stores.OwnerOffer.Entry y :=
    fun y hy => (st.live y (by simp [hy])).entry st.inv.left
  have first := restart st.left.caller st.left.row scan.out.left off.1 lmem entry used lc lp dl gl
  obtain ⟨run,pc⟩ := first.active.run
  have pre := Issue.OwnerExit.stopped x.h run (by rw [pc]; cases h <;> decide)
  exact ⟨fun _ ok => .steps run (.next ok),19,pre,le_rfl⟩

theorem suspended (bucket : RootBucket x h A c L s s n) (small : n+1 < 2^21)
    (draw : Drawn c 1 n) (st : BucketState h c s s (p::xs) q) (live : Evidence A c L s s (p::xs))
    (scan : RootScan x.h x.p h c s s u u (p::xs) q)
    (dl : answered x h u i) (gl : Resume (rootTree h) (atOffer h u) i) :
    Suspended x h i (heapBlocks h s c) (rank A c L s 1 + 37) := by
  have path : Reach x h c q s s (p::xs) (reload h i) (reload h i) xs :=
    .next .start st scan dl dl gl gl
  obtain ⟨walk,next⟩ := st.next scan dl dl gl gl
  have state : RootBucket x h A c L (reload h i) (reload h i) n :=
    ⟨bucket.carry.reach path,bucket.context.reach path,bucket.dir.reach live path,
      bucket.rest.reach path,xs,q,next,live.reach path⟩
  have update := rootPath path
  refine ⟨A,c,L,reload h i,n,reloadBill st scan dl gl,walk.left,next.left.caller.stack,
    state,small,draw,(Reserve.heapSame update h c).symm,?_⟩
  rw [Reserve.rankSame update]

#print axioms reloadBill
#print axioms suspended
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
