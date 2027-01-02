import SignLogA5TipCut2752

/-! See SignLogA5Induction2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (OffCursor)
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

theorem tipReturn (f : Front x d w target y z a b) (held : Held a b s t)
    (old : Both x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len K fills parent,
      OwnerWalk x.h x.p s t u v len ∧
      GoodBlocks x.h Issue.ownerStop (.leaf x.p) s u len (fills+1) ∧
      blockAllowance (bump c j 1) K u + (fills+1) = blockAllowance c L s ∧
      NewRow x A (bump c j 1) K u v (j/2) parent ∧
      rank A (bump c j 1) K u (j/2) + suffix parent 0 + (6+len) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  have la := f.offers.1.move held.left
  have lb := f.offers.2.move held.right
  obtain ⟨u,v,len,K,fills,walk,trace,debit,book,out,_,cost⟩ :=
    old.ok.book.tipRun x.h old.ctx.data la lb leaf hi left right old.twins
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have l := left.finish old.ok.book.left leaf hi old.ctrl one
  have r := right.finish old.ok.book.right leaf hi old.ctrl' two
  have next : Both x A (bump c j 1) K u v := by
    refine ⟨old.origins.tip old.ok.book.left leaf hi left la out,
      ⟨book,old.ok.fit.tip old.ok.book.left leaf hi left one⟩,
      ⟨old.ctx.desc.tip old.ok.book walk leaf hi left right la lb out.toExtended,old.ctx.data.move l.copy r.copy⟩,
      old.dir.tip old.ctx.desc old.ok.book la walk leaf hi left right out.toExtended,
      headUpdate old.heads l.update,l.active,r.active,old.space.update l.update,
      old.other.update r.update,l.control,r.control,out.flag,?_⟩
    rw [walk.left.quiet.number]; exact old.more
  obtain ⟨m,src,prev,wait⟩ := spine.pop (by omega)
  have after := prev.returnTo src l.update r.update
  have idle := (rest.skip j).returnTo src l.update r.update (by intro lt; omega)
  have fresh := next.fresh (by omega : 1 < j/2) (wait.supplied src l.update r.update)
    after idle l.pc r.pc (by rw [l.ptr,← src]) (by rw [r.ptr,← src])
  have counter : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  have paid := blockAllowance_append old.left.toInventory (by omega : 1 ≤ j) hi left.room l.update debit counter
  exact ⟨u,v,len,K,fills,m,walk,trace,paid,fresh,
    Reserve.rankTip leaf hi old.left.toInventory left.room wait.left src l.update cost A⟩

theorem Seeking.tip (a' : Seeking x A c L s t j)
    (leaf : h.count ≤ j) (room : endAt s j < limitAt s j)
    (f : Front x d w target y z a b) (held : Held a b s t)
    (ih : Smaller x h a b (rank A c L s j)) : Within x a b s t (rank A c L s j) := by
  have old := a'.both
  have free := old.room a'.lo a'.hi room
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left a'.pc a'.ptr leaf a'.hi room
  obtain ⟨o,run',pc',ptr',two⟩ := tipTest old.right a'.pc' a'.ptr' leaf a'.hi free
  have enter := staticWalk x run run' one two (by rw [pc]; cases h <;> decide) (pc'.trans pc.symm)
  have here := enter.held held
  have now := old.same one two
  have left : AtTip h c i j :=
    ⟨now.left,now.space,menuParams f.pair.first here.left,pc,ptr,by
      simpa only [(sameFrames one two c j).finish,(sameFrames one two c j).limit] using room⟩
  have right : AtTip h c o j :=
    ⟨now.right,now.other,menuParams f.pair.second here.right,pc',ptr',now.room a'.lo a'.hi left.room⟩
  obtain ⟨u,v,len,K,_,parent,walk,_,_,cut,cost⟩ := tipReturn f here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  let M := rank A (bump c j 1) K u (j/2) + suffix parent 0
  have next := ih (by dsimp [M]; omega : M < rank A c L s j) (walk.held here) (.fresh cut)
  exact (next.prepend (B := M+len) walk le_rfl).prepend enter (by dsimp [M]; omega)

theorem Seeking.tipBlocks (a' : Seeking x A c L s t j)
    (leaf : h.count ≤ j) (room : endAt s j < limitAt s j)
    (f : Front x d w target y z a b) (held : Held a b s t)
    (ih : BlockSmaller x h a b (rank A c L s j)) : OwnerBlockRun (SuccessAt x a b) x.h x.p s (blockAllowance c L s) := by
  have old := a'.both
  have free := old.room a'.lo a'.hi room
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left a'.pc a'.ptr leaf a'.hi room
  obtain ⟨o,run',pc',ptr',two⟩ := tipTest old.right a'.pc' a'.ptr' leaf a'.hi free
  have out : ¬ Direct.inside Issue.OwnerExit.windows i.pc := by rw [pc]; cases h <;> decide
  have enter := staticWalk x run run' one two out (pc'.trans pc.symm)
  have dry := drySteps (Issue.OwnerExit.stopped x.h run out) run
  have here := enter.held held
  have now := old.same one two
  have left : AtTip h c i j :=
    ⟨now.left,now.space,menuParams f.pair.first here.left,pc,ptr,by
      simpa only [(sameFrames one two c j).finish,(sameFrames one two c j).limit] using room⟩
  have right : AtTip h c o j :=
    ⟨now.right,now.other,menuParams f.pair.second here.right,pc',ptr',now.room a'.lo a'.hi left.room⟩
  obtain ⟨u,v,len,K,fills,parent,walk,trace,paid,cut,cost⟩ := tipReturn f here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  have less : rank A (bump c j 1) K u (j/2) + suffix parent 0 < rank A c L s j := by omega
  have next := ih less (walk.held here) (.fresh cut)
  have bound := next.prependWalk walk trace
  rw [Nat.add_comm (fills+1),paid] at bound
  rw [blockAllowance_keep (sameUpdate one) (congrArg BitVec.toNat enter.left.quiet.number)] at bound
  exact bound.prependDry enter dry

#print axioms tipReturn
#print axioms Seeking.tip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
