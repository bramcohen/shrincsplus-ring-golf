import SignLogA5TipCut2752

/-! See SignLogA5Induction2752.md. -/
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

theorem tipReturnFor {D : MenuRelation} [MenuMoves D] {oracle : Hash}
    (la : OfferAt x.p s) (lb : OfferAt x.p t)
    (reads : TipReads x.h oracle x.p A c L s t j) (answers : Sides.RootAnswers x.h oracle x.p)
    (old : BothFor D x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, OwnerWalkFor x.h oracle x.p s t u v len ∧ BoundaryFor D x h u v M ∧
      M+(6+len) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  obtain ⟨u,v,len,K,walk,book,out,_,cost⟩ :=
    old.ok.book.tipRunFor x.h reads answers la lb leaf hi left right old.twins
  obtain ⟨_,_,one,two,_⟩ := out.calls
  have l := left.finish old.ok.book.left leaf hi old.ctrl one
  have r := right.finish old.ok.book.right leaf hi old.ctrl' two
  have next : BothFor D x A (bump c j 1) K u v := by
    refine ⟨old.origins.tip old.ok.book.left leaf hi left la out,
      ⟨book,old.ok.fit.tip old.ok.book.left leaf hi left one⟩,
      ⟨old.ctx.desc.tip old.ok.book walk leaf hi left right la lb out.toExtended,MenuMoves.move old.ctx.data l.copy r.copy⟩,
      old.dir.tip old.ctx.desc old.ok.book la walk leaf hi left right out.toExtended,
      headUpdate old.heads l.update,l.active,r.active,old.space.update l.update,
      old.other.update r.update,l.control,r.control,out.flag,?_⟩
    rw [walk.left.quiet.number]; exact old.more
  obtain ⟨m,src,prev,wait⟩ := spine.pop (by omega)
  have after := prev.returnTo src l.update r.update
  have idle := (rest.skip j).returnTo src l.update r.update (by intro lt; omega)
  have fresh := next.fresh (by omega : 1 < j/2) (wait.supplied src l.update r.update)
    after idle l.pc r.pc (by rw [l.ptr,← src]) (by rw [r.ptr,← src])
  exact ⟨u,v,len,_,walk,.fresh fresh,
    Reserve.rankTip leaf hi old.left.toInventory left.room wait.left src l.update cost A⟩

#print axioms tipReturnFor

theorem tipReturn (f : Front x d w target y z a b) (held : Held a b s t)
    (old : Both x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, OwnerWalk x.h x.p s t u v len ∧ Boundary x h u v M ∧
      M+(6+len) ≤ rank A c L s j :=
  tipReturnFor (D := MenuData) (oracle := x.h) (f.offers.1.move held.left) (f.offers.2.move held.right)
    (fun _ _ => Sides.ProbeReads.single old.ctx.data) (by intro s _ g l r; rfl)
    old leaf hi left right spine rest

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
  obtain ⟨u,v,len,M,walk,cut,cost⟩ := tipReturn f here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  have next := ih (by omega : M < rank A c L s j) (walk.held here) cut
  exact (next.prepend (B := M+len) walk le_rfl).prepend enter (by omega)

#print axioms tipReturn
#print axioms Seeking.tip
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
