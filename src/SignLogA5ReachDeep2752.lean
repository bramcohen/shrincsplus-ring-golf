import SignLogA5ReachPrepend2752

/-! A single charged scan, shared by new rows and suspended searches. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height Lazy)
open Stores.Owner.Heap (width)
open Cache (Slot)
open Reserve (rank heapBlocks heapSame)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

def OnMatch (x : Paid) (h : Height) (a : MachineState) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u j n k r},
    Held a a u u → frame x u → MatchCut x A c L u u j n k r →
    minimal x h a u c (rank A c L u j - 40)

variable {x : Paid} {h : Height} {s u a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {j n k B M : ℕ} {result : Option ℕ}

theorem scan (cut : Scanning x A c L s s j n k B) (held : Held a a s s) (fr : frame x s)
    (handle : OnMatch x h a) (over : M ≤ 28) (pos : 0 < M)
    (run : Steps image s (M+Deep.price n k result) (M+Deep.price n k result) u)
    (l : Deep.Outcome h s u j n k result) : minimal x h a s c B := by
  have lo := cut.deep
  have hi := cut.hi
  have := width h
  have bound : j < 128 := by omega
  have left := scanUpdate bound l.change
  have next := cut.both.scan lo hi l l
  have path := cut.spine.cursor left left
  have stable := l.stable bound
  obtain ⟨fu,num,pads⟩ := stableFrame fr stable next.left.base
  have held' := held.quiet stable.quiet stable.quiet
  have balance := heapSame left h c
  have pre := Issue.OwnerExit.stopped x.h run (by rw [l.dest]; split <;> cases h <;> decide)
  have bill : Charge x.h s u 0 (M+Deep.price n k result) :=
    ⟨fun _ ok => .steps run (.next ok),_,pre,by omega⟩
  cases result with
  | none =>
    change Lazy.Advanced h (Deep.linked h s) u j n k at l
    have ready : Seeking x A c L u u j :=
      ⟨next,lo.le,by omega,l.pc,l.pc,l.ptr,l.ptr,path,
        cut.rest.exhausted cut.draw cut.left cut.right l l⟩
    have cost := cut.balance.empty lo hi left l.cursor
    let b := heapBlocks h u c
    let o := ordinary b (rank A c L u j) u
    have chk : checkpoints x h a b o u := ⟨held',_,_,.seek ready,le_rfl,le_rfl⟩
    refine ⟨u,0,_,bill,.inr ⟨fu,num,pads,b,o,?_,?_,.inl ⟨chk,?_⟩⟩⟩ <;>
      simp only [o,b,ordinary] <;> omega
  | some i =>
    change Lazy.Hit h (Deep.linked h s) u j n k i at l
    have saved := l.saved (Deep.rowLink h cut.left)
    have cost := cut.balance.hit lo hi left next.ok.book.left cut.draw saved.1 saved.2
    have hit : MatchCut x A c L u u j n k i :=
      ⟨next,lo,hi,scanRoom left cut.room,cut.draw,path,cut.rest.cursor left left,s,s,
        ⟨cut.both.left,cut.left,l,next.space,next.ok.book.left⟩,
        ⟨cut.both.right,cut.right,l,next.other,next.ok.book.right⟩⟩
    exact Turn.prepend (handle held' fu hit) bill num pads balance.le (by unfold ordinary; omega)

#print axioms scan
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
