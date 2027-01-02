import Uniform2752NonceTrackRoot
import Uniform2752NonceTrackSeek
import Uniform2752NonceTrackDeep

/-! NonceTrackedBoundary2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Attached.Route (height)
open Alias29.U2752.LogCap.OwnerPass (slots)
open Reserve (rank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (physicalZeros vectorAt)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

section
variable {x : Paid} {oracle : Hash} {h : Height} {s t d w y z a b b₀ : MachineState}
    {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n k r B target : ℕ}

theorem MatchCutFor.trackReturn {D : MenuRelation} [MenuMoves D]
    (cut : MatchCutFor D x A c L s t j n k r)
    (child : j = 2 ∨ j = 3) (f : Front x d w target y z a b₀)
    (launch : Launch x d w) (start : LocalSeek x.p target b)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q) (eq : h = height x.p)
    (held : Held a b s t) (ih : TrackSmaller D x oracle h a b B) (less : rank A c L s j - 40 < B) :
    TrackWithin L x oracle a b s t (rank A c L s j - 40) := by
  have old := cut.both
  have floor := Reserve.floor A c L s j
  obtain ⟨b₁,b₂,left,right⟩ := cut.rows
  let R := rank A c L s j - 40 - 2613 + 40*slots s
  have budget : rank A c L s j - 40 + 40*slots s = R+2613 := by unfold R; omega
  unfold TrackWithin
  rw [budget]
  apply old.ctx.trackIndexed eq (joinAnswersOfPublic (x := x) agree) old.ok old.heads old.dir left right child cut.draw cut.room
    old.twins old.ctrl old.ctrl' held (by unfold R; omega)
  intro u v keep one two amount write pair
  obtain ⟨m,src,prev,wait⟩ := cut.spine.pop cut.deep
  have rest := cut.rest.returnTo src pair.left.update pair.right.update (fun _ => pair.rest child cut.draw)
  have sup := wait.supplied src pair.left.update pair.right.update
  rw [show j/2 = 1 by omega] at src rest sup
  have saved := left.hit.saved (Deep.rowLink h left.row)
  have cost := Reserve.chargeIndexed old.ok.book.left pair.sound.book.left child cut.draw
    saved.1 saved.2 pair.left cut.room L
  have room := Reserve.floor A (bump c j 1) L u 1
  have more : Stores.OwnerOffer.count u ≠ 0 := by rw [amount]; exact old.more
  have same : slots u = slots s := congrArg BitVec.toNat amount
  have born := old.origins.indexed old.ctx.desc.left old.ctx.desc.root left cut.draw write
  have path := pair.trackRoot f launch start agree eq room keep src sup rest born one two more (by
    intro i o held' ok ctx tables origins exit update
    have rankEq := Reserve.rankSame update A (bump c j 1) L 1
    have smaller : rank A (bump c j 1) L i 1 < B := by omega
    have next := ih smaller held' (.seek (exit.seek ok ctx tables origins))
    rw [rankEq] at next
    exact next)
  exact path.weaken (by unfold R; omega) (by unfold R; omega)

end

theorem trackedLaunch {x : Paid} {g : Hash} {a b b₀ d w y z : MachineState} {target : ℕ}
    (f : Front x d w target y z a b₀) (launch : Launch x d w) (rows : OrdinaryRows x a)
    (start : LocalSeek x.p target b)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b)
    (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
    (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q) :
    TrackBudget (∅ : Finset (Slot (height x.p))) x g a b a b 666311421 666311421 := by
  apply trackInitial f rows start high
  apply trackProgress f start same agree
  intro B ih A c L s t j n k r held cut less
  by_cases deep : 4 ≤ j
  · exact cut.trackDeep deep (joinAnswersOfPublic (x := x) agree) held ih less
  have := cut.deep
  exact cut.trackReturn (by omega) f launch start agree rfl held ih less

#print axioms MatchCutFor.trackReturn
#print axioms trackedLaunch
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
