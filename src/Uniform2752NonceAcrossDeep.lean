import Uniform2752NonceAcrossScan
import Uniform2752NonceOwnerPublic
import SignLogA5DeepReturn2752

/-! Deep matches with a public join answer. See NonceAcrossJoin2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Stores.Owner.Heap (bump)
open Cache (Slot)
open Reserve (rank suffix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {x : Paid} {oracle : Hash} {h : Height} {s t a b : MachineState} {j n k r B : ℕ}
    {A c : ℕ → ℕ} {L : Finset (Slot h)}

theorem joinAnswersOfPublic (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → oracle Q = x.h Q) :
    JoinAnswers x.h oracle x.p := by
  intro s tag tree
  exact agree _ (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicJoin tag tree)

theorem MatchCutFor.acrossDeep {D : MenuRelation} [MenuMoves D]
    (cut : MatchCutFor D x A c L s t j n k r) (deep : 4 ≤ j)
    (answers : JoinAnswers x.h oracle x.p)
    (held : Held a b s t) (ih : AcrossSmaller D x oracle h a b B) (less : rank A c L s j - 40 < B) :
    AcrossWithin x oracle a b s t (rank A c L s j - 40) := by
  have w := cut.both
  obtain ⟨b₁,b₂,l,z⟩ := cut.rows
  obtain ⟨u,v,walk,ok,left,right,write,twins,desc⟩ :=
    w.ctx.desc.matchPairFor w.ok x.h answers l z deep cut.hi cut.draw cut.room w.twins
  have both : BothFor D x A (bump c j 1) L u v := by
    refine ⟨w.origins.deep w.ctx.desc.left l cut.draw write,ok,⟨desc,MenuMoves.move w.ctx.data left.copy right.copy⟩,
      w.dir.deep w.ctx.desc w.space w.other deep left right,headUpdate w.heads left.update,
      left.active,right.active,left.space,right.space,left.control w.ctrl,right.control w.ctrl',
      twins,?_⟩
    rw [walk.left.quiet.number]; exact w.more
  obtain ⟨m,src,prev,last⟩ := cut.spine.pop cut.deep
  have next := both.fresh (by omega : 1 < j/2) (last.supplied src left.update right.update)
    (prev.returnTo src left.update right.update)
    (cut.rest.returnTo src left.update right.update
      (fun hi => deepRest left right ok.book cut.deep hi cut.draw))
    left.pc right.pc (by rw [left.ptr,← src]) (by rw [right.ptr,← src])
  have saved := l.hit.saved (Deep.rowLink h l.row)
  have cost := Reserve.chargeDeep w.ok.book.left ok.book.left deep cut.hi cut.draw
    saved.1 saved.2 left cut.room last.left src L
  have le : rank A (bump c j 1) L u (j/2) + suffix m 0 < B := by omega
  exact (ih le (walk.held held) (.fresh next)).prepend walk cost

#print axioms joinAnswersOfPublic
#print axioms MatchCutFor.acrossDeep
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
