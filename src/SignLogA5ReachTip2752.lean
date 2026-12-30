import SignLogA5ReachBook2752

/-! Physical tip return on one stopped path. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Paid} {a b : MachineState}
  {B M : ℕ}
variable {result : Option ℕ} {r : ℕ} {l o : MachineState}
open Stores.Owner.Lazy (source)
variable {d w y z : MachineState} {target : ℕ}

namespace Physical
open Reserve (heapBlocks)
open RowWindow (Charge)

theorem tipPaid (la : OfferAt x.p s) (held : Held a a s s) (fr : frame x s)
    (old : Both x A c L s s) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (spine : Spine h c s s j) (rest : Resting h A c s s 0) :
    minimal x h a s c (rank A c L s j - 6) := by
  have size : 3 < h.count := by cases h <;> decide
  obtain ⟨u,v,len,K,first,second,walk,book,out,_,cost⟩ :=
    old.ok.book.paidTip x.h old.ctx.data la la leaf hi left left rfl
  have same := first.same second
  subst v
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have l := left.finish old.ok.book.left leaf hi old.ctrl one
  have r := left.finish old.ok.book.right leaf hi old.ctrl' two
  have next : Both x A (bump c j 1) K u u := by
    refine ⟨⟨book,old.ok.fit.tip old.ok.book.left leaf hi left one⟩,
      ⟨old.ctx.desc.tip old.ok.book walk leaf hi left left la la out,old.ctx.data.move l.copy r.copy⟩,
      old.dir.tip old.ctx.desc old.ok.book la walk leaf hi left left out,
      headUpdate old.heads l.update,l.active,r.active,old.space.update l.update,
      old.other.update r.update,l.control,r.control,out.flag,?_⟩
    rw [walk.left.quiet.number]; exact old.more
  obtain ⟨m,src,prev,wait⟩ := spine.pop (by omega)
  have after := prev.returnTo src l.update r.update
  have idle := (rest.skip j).returnTo src l.update r.update (by intro lt; omega)
  have fresh := next.fresh (by omega : 1 < j/2) (wait.supplied src l.update r.update)
    after idle l.pc r.pc (by rw [l.ptr,← src]) (by rw [r.ptr,← src])
  have rankLe := Reserve.rankTip leaf hi old.left.toInventory left.room wait.left src l.update cost A
  have debit := Reserve.heapDebit old.left.toInventory (j := j) (by omega) hi left.room l.update
  rw [Reserve.slotBlocks,if_neg (by omega)] at debit
  obtain ⟨fu,num,pads⟩ := stableFrame fr walk.left l.active.base
  let b := heapBlocks h u (bump c j 1)
  let o := ordinary b (rank A (bump c j 1) K u (j/2) + suffix m 0) u
  have chk : checkpoints x h a b o u :=
    ⟨walk.held held,_,_,.fresh fresh,le_rfl,le_rfl⟩
  refine ⟨u,49,len+116,first.charge,.inr ⟨fu,num,pads,b,o,?_,?_,.inl ⟨chk,?_⟩⟩⟩ <;>
    simp only [o,b,ordinary] <;> omega

theorem paidTips (offers : OfferAt x.p a) (init : SearchStart h z a) : OnTip x h a := by
  intro A c L s j node held fr leaf room
  have old := node.both
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left node.pc node.ptr leaf node.hi room
  have out : ¬ Direct.inside Issue.OwnerExit.windows i.pc := by rw [pc]; cases h <;> decide
  have bill : Charge x.h s i 0 6 :=
    ⟨fun _ ok => .steps run (.next ok),6,Issue.OwnerExit.stopped x.h run out,le_rfl⟩
  have enter := staticWalk x run run one one out rfl
  have here := enter.held held
  have now := old.same one one
  have left : AtTip h c i j :=
    ⟨now.left,now.space,menuParams init here.left,pc,ptr,by
      simpa only [(sameFrames one one c j).finish,(sameFrames one one c j).limit] using room⟩
  obtain ⟨fi,num,pads⟩ := stableFrame fr enter.left now.left.base
  have tail := tipPaid (offers.move here.left) here fi now leaf node.hi left
    (node.spine.move (fun i _ _ _ => sameFrames one one c i))
    (node.rest.move (fun i _ _ _ => sameFrames one one c i))
  have floor := Reserve.floor A c L s j
  unfold minimal at tail ⊢
  apply Turn.prepend tail bill num pads
  · exact (Reserve.heapSame (sameUpdate one) h c).le
  · rw [ordinary,ordinary,Reserve.heapSame (sameUpdate one),Reserve.rankSame (sameUpdate one),num]
    omega

#print axioms tipPaid
#print axioms paidTips
end Physical
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
