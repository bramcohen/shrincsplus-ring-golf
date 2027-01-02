import Uniform2752NonceTrackedTip
import Uniform2752NonceTrackBudget
import Uniform2752NonceMixedReturn

/-! NonceTrackedBoundary2752. -/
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

theorem tipTrackReturn {D : MenuRelation} [MenuMoves D] {oracle : Hash}
    (la : OfferAt x.p s) (lb : OfferAt x.p t)
    (reads : TrackedTipReads x.h oracle x.p A c L s t j) (answers : Sides.RootAnswers x.h oracle x.p)
    (old : BothFor D x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, ∃ (K : Finset (Slot h)), OwnerWalkFor x.h oracle x.p s t u v len ∧
      L ⊆ K ∧ GoodAt x.p oracle (fun z : Slot h => z ∈ K) t v len ∧ TrackCut D x K u v M ∧
      M+(6+len) ≤ rank A c L s j := by
  have size : 3 < h.count := by cases h <;> decide
  obtain ⟨u,v,len,K,walk,trace,book,out,inc,cost⟩ :=
    old.ok.book.tipTracked x.h reads answers la lb leaf hi left right old.twins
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
  exact ⟨u,v,len,_,K,walk,inc,trace,.fresh fresh,
    Reserve.rankTip leaf hi old.left.toInventory left.room wait.left src l.update cost A⟩

#print axioms tipTrackReturn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner (Height)
open Cache (Slot)
open Reserve (rank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros trackedProbe)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

theorem mixedTrackReturn {x : Paid} {oracle : Hash} {h : Height} {s t a b : MachineState}
    {A c : ℕ → ℕ} {L : Finset (Slot h)} {j y : ℕ}
    (size : h = height x.p) (pos : OfferAt x.p a) (start : LocalSeek x.p y b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) oracle)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (held : Held a b s t)
    (old : BothFor (mixedMenu a b) x A c L s t) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (left : AtTip h c s j) (right : AtTip h c t j)
    (spine : Spine h c s t j) (rest : Resting h A c s t 0) :
    ∃ u v len M, ∃ (K : Finset (Slot h)), OwnerWalkFor x.h oracle x.p s t u v len ∧
      L ⊆ K ∧ GoodAt x.p oracle (fun z : Slot h => z ∈ K) t v len ∧
      TrackCut (mixedMenu a b) x K u v M ∧ M+(6+len) ≤ rank A c L s j := by
  subst h
  refine tipTrackReturn (D := mixedMenu a b) (pos.move held.left) (start.pos.move held.right)
    ?_ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.rootAnswers agree) old leaf hi left right spine rest
  intro o _
  obtain ⟨a',history,rows,_⟩ := old.origins.history
  exact trackedProbe rows history start (a₀ := a) old.ctx.data same
    (left.entry old.ok.book.left leaf hi).1 (left.tipBound leaf hi) o

#print axioms mixedTrackReturn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
