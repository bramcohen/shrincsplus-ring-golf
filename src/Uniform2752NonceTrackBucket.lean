import Uniform2752NonceTrackOffer
import Uniform2752NoncePublicReload
import Uniform2752NonceTrackIndex
import Uniform2752NonceAcrossBucket

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (Drawn Update)
open Stores.OwnerOffer (count)
open Cache (Slot)
open Reload
open Attached.Route (height)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open TopSeek (side)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count (Ordered)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

theorem trackBucket {x : Paid} {oracle : Hash} {D : MenuRelation} [MenuMoves D]
    {a b b₀ e w y z l r : MachineState} {h : Height} {A c : ℕ → ℕ} {L : Finset (Slot h)}
    {target B n : ℕ} {ys : List Word} {q : Word}
    (f : Front x e w target y z a b₀) (launch : Launch x e w) (start : LocalSeek x.p target b)
    (agree : ∀ Q, Ordered.publicAt x.p Q → oracle Q = x.h Q)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (origins : Origins x h A c L l) (ctx : ContextFor D h x.p l r) (dir : Directory A c l r)
    (rest : Resting h A c l r 1) (carry : RootCarry h l r n)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (empty : ∀ {i j}, Held a b i j → Sound A c L i j → ContextFor D h x.p i j →
      Directory A c i j → Origins x h A c L i → RootExit x h A c i j → Update l i 1 0 →
      TrackWithin L x oracle a b i j B) :
    TrackBudget L x oracle a b l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  have tree : rootTree h = x.caller := by rw [eq,x.rootTree_eq]
  suffices loop : ∀ (s t : MachineState) (xs : List Word), Reach x h c q l r ys s t xs →
      Held a b s t → BucketState h c s t xs q →
      TrackBudget L x oracle a b s t (B+18+40*slots s+credit s) (B+18+40*slots s+credit t)
    from loop l r ys .start held st
  intro s t xs path keep now
  induction xs generalizing s t with
  | nil =>
    obtain ⟨u,v,pub,scan⟩ := publicRootScan x.h x.p now.inv now.left.caller.scan now.right.caller.scan
      now.first now.second now.live
    obtain ⟨i,j,step,moved⟩ := now.publicEmpty (x := x) scan oracle
    have reached := live.reach path
    have next := empty (step.held (scan.walk.held keep)) (reached.empty now scan moved)
      ((ctx.reach path).empty now scan moved)
      ((dir.reach live path).empty reached.book.left now scan moved)
      ((origins.reach live path).advance reached.book.left now scan moved)
      ((carry.reach path).exit eq small draw now scan moved (rest.reach path)) (rootEnd path now scan moved)
    have same : slots i = slots s := by
      unfold slots
      rw [step.left.quiet.number,scan.walk.left.quiet.number]
    unfold TrackWithin at next
    exact (prependTrack (pub oracle) (prependTrack step next)).weaken (by omega) (by omega)
  | cons p xs ih =>
    obtain ⟨u,v,pub,scan⟩ := publicRootScan x.h x.p now.inv now.left.caller.scan now.right.caller.scan
      now.first now.second now.live
    have pass := now.right.row.paid.trans now.left.row.paid.symm
    have bit := now.right.bit.trans ((congrArg side now.step).trans now.left.bit.symm)
    obtain ⟨step,roots,left,right⟩ := scan.publicOffer now.left.caller now.right.caller now.drawn
      pass bit now.source now.twins oracle
    rw [tree] at left right
    have here := step.held (scan.walk.held keep)
    have num : count (atOffer h u) = count s :=
      step.left.quiet.number.trans scan.walk.left.quiet.number
    have more : count (atOffer h u) ≠ 0 := by rw [num]; exact now.more
    have amount : slots (atOffer h u) = slots s := congrArg BitVec.toNat num
    have pos : 0 < slots s := by
      by_contra bad
      apply now.more
      apply BitVec.eq_of_toNat_eq
      change slots s = 0
      omega
    let budget := B+39+40*(slots s-1)
    have enough : 84845 ≤ budget := by unfold budget; omega
    have offer : TrackBudget L x oracle a b (atOffer h u) (atOffer h v)
        (budget + credit (atOffer h u)) (budget + credit (atOffer h v)) := by
      apply trackOffer f launch start agree here roots
        ((live.reach path).pairedBook (x := x) now scan).cache left right more enough enough
      · intro i j dl dr hit hit'
        rw [← tree] at dl dr
        have reads := (live.reach path).hit eq now scan
        exact ⟨reads,origins.onHit live eq path now scan here dl dr hit hit' reads.1⟩
      · intro i j dl dr gl gr after _ _ dec
        rw [← tree] at dl dr gl gr
        obtain ⟨_,reloads,_,newState⟩ := now.publicNext scan dl dr gl gr oracle
        have tail := ih (reload h i) (reload h j) (.next path now scan dl dr gl gr)
          (reloads.held after) newState
        have same : slots (reload h i) = slots i := rfl
        exact (prependTrack reloads tail).weaken (by unfold budget; omega) (by unfold budget; omega)
    exact (prependTrack (pub oracle) (prependTrack step offer)).weaken
      (by unfold budget; omega) (by unfold budget; omega)

#print axioms trackBucket
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
