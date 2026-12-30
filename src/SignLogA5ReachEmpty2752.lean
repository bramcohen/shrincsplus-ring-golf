import SignLogA5ReachScan2752

/-! Physical empty bucket returns to an ordinary root seek. See A5Reach2752.md. -/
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

theorem emptyBucket (eq : h = height x.p) (held : Held a a s s) (fr : frame x s)
    (bucket : RootBucket x h A c L s s n) (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (st : BucketState h c s s [] q) (live : Evidence A c L s s []) :
    minimal x h a s c (rank A c L s 1 + 18) := by
  obtain ⟨u,run,scan⟩ := scanOnce x.h x.p st
  have pc : u.pc = h.seek+204 := scan.pc.trans (if_pos rfl)
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  obtain ⟨v,steps,next,wr,_⟩ := advance pc node
  obtain ⟨off,_,zero⟩ := advanced node wr
  have moved : Moved h c u u v v :=
    ⟨off_frames off off scan.frames,next,next,wr,wr,rfl,zero,zero⟩
  have pre := Issue.OwnerExit.stopped x.h steps (by rw [next]; cases h <;> decide)
  have bill : Charge x.h u v 0 4 := ⟨fun _ ok => .steps steps (.next ok),4,pre,le_rfl⟩
  have exit := bucket.carry.exit eq small draw st scan moved bucket.rest
  have seek := exit.seek (live.empty (x := x) st scan moved)
    (bucket.context.empty (x := x) st scan moved)
    (bucket.dir.empty (x := x) live.book.left st scan moved)
  have update := rootEnd (x := x) .start st scan moved
  have stable := scan.walk.left.trans (cursorStable off)
  obtain ⟨fv,num,pads⟩ := stableFrame fr stable seek.both.left.base
  let b := heapBlocks h v c
  let o := ordinary b (rank A c L v 1) v
  have chk : checkpoints x h a b o v :=
    ⟨held.quiet stable.quiet stable.quiet,_,_,.seek seek,le_rfl,le_rfl⟩
  refine ⟨v,0,18,run.trans bill,.inr ⟨fv,num,pads,b,o,?_,?_,.inl ⟨chk,?_⟩⟩⟩ <;>
    simp only [o,b,ordinary,Reserve.rankSame update,Reserve.heapSame update,num] <;> omega

#print axioms emptyBucket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
