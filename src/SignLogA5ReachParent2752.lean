import SignLogA5ReachStored2752

/-! Return a nonindexed match to its parent on the physical diagonal. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Reserve (rank heapBlocks suffix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

variable {x : Paid} {h : Height} {s a : MachineState} {A c : ℕ → ℕ}
    {L : Finset (Slot h)} {j n k r : ℕ}

theorem deepMatch (held : Held a a s s) (fr : frame x s)
    (cut : MatchCut x A c L s s j n k r) (deep : 4 ≤ j) :
    minimal x h a s c (rank A c L s j - 40) := by
  have w := cut.both
  obtain ⟨_,_,l,_⟩ := cut.rows
  obtain ⟨u,bill,stable,ok,left,desc⟩ := cut.billed deep
  have both : Both x A (bump c j 1) L u u := by
    refine ⟨ok,⟨desc,w.ctx.data.move left.copy left.copy⟩,
      w.dir.deep w.ctx.desc w.space w.other deep left left,headUpdate w.heads left.update,
      left.active,left.active,left.space,left.space,left.control w.ctrl,left.control w.ctrl',
      rfl,?_⟩
    rw [stable.quiet.number]; exact w.more
  obtain ⟨m,src,prev,last⟩ := cut.spine.pop cut.deep
  have next := both.fresh (by omega : 1 < j/2) (last.supplied src left.update left.update)
    (prev.returnTo src left.update left.update)
    (cut.rest.returnTo src left.update left.update
      (fun hi => deepRest left left ok.book cut.deep hi cut.draw))
    left.pc left.pc (by rw [left.ptr,← src]) (by rw [left.ptr,← src])
  have saved := l.hit.saved (Deep.rowLink h l.row)
  have cost := Reserve.chargeDeep w.ok.book.left ok.book.left deep cut.hi cut.draw
    saved.1 saved.2 left cut.room last.left src L
  have debit := Reserve.heapDebit w.left.toInventory (j := j) cut.deep.le (by have := cut.hi; omega)
    cut.room left.update
  rw [Reserve.slotBlocks,if_pos cut.hi] at debit
  obtain ⟨fu,num,pads⟩ := stableFrame fr stable left.active.base
  let b := heapBlocks h u (bump c j 1)
  let o := ordinary b (rank A (bump c j 1) L u (j/2) + suffix m 0) u
  have chk : checkpoints x h a b o u :=
    ⟨held.quiet stable.quiet stable.quiet,_,_,.fresh next,le_rfl,le_rfl⟩
  refine ⟨u,1,7*c j+72,bill,.inr ⟨fu,num,pads,b,o,?_,?_,.inl ⟨chk,?_⟩⟩⟩ <;>
    simp only [o,b,ordinary] <;> omega

def Indexed (x : Paid) (h : Height) (a : MachineState) : Prop :=
  ∀ {A c : ℕ → ℕ} {L : Finset (Slot h)} {u j n k r},
    Held a a u u → frame x u → MatchCut x A c L u u j n k r → j = 2 ∨ j = 3 →
    minimal x h a u c (rank A c L u j - 40)

theorem seekCases (back : OnResume x h a) (tip : OnTip x h a) (indexed : Indexed x h a) : Remaining x h a := by
  apply remaining back tip
  intro A c L s j n k r held fr cut
  by_cases deep : 4 ≤ j
  · exact deepMatch held fr cut deep
  · exact indexed held fr cut (by have := cut.deep; omega)

#print axioms deepMatch
#print axioms seekCases
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
