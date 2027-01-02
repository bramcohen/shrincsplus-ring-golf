import ReaderSharedCatalog2752
import Uniform2752NonceReachedTransfer

/-! Earlier blocked picks are inactive, as in ReaderOrderedActivePrefix2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid FirstTrial HasOffer)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Uniform2752.Digest (pick)
open Count (shot_iff)
open BankHistory (Blocked)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

namespace ReturnChoice.Source.ReplayVisits
theorem blocked_first_no_offer {w : Trial Empty} {m : Message} {x : Paid}
    {pair : Node × Node} {p : P} {a : BitVec 256}
    (trial : FirstTrial x w.sk m w.h pair a p)
    (top : evalWithAnswerFn w.h (_root_.Alias29.U2752.Top.root _root_.Alias29.U2752.Top.scanFull w.sk) = some pair)
    (hit : pick (mark pair) a = some p) (blocked : Blocked w m pair p) : ¬ HasOffer x := by
  intro offered
  have visits := (normalizedShot trial top hit x.r).mp ((shot_iff trial.place).mp offered)
  exact notBlocked hit visits blocked

#print axioms blocked_first_no_offer
end ReturnChoice.Source.ReplayVisits

namespace SignedRow
open ReturnChoice.Source (EligiblePaid)
variable {J Z R : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)

theorem ordered_active_prefix (t : Member F T a D R) :
    let s := issuedSource (orderedData d (offerInputs input f)) hb Q t
    s.PrefixMask D s.menu.active := by
  intro s
  refine ⟨s.wins_active D,?_⟩
  intro p before active
  obtain ⟨w,m,z,reach,i,_,_,_,prior,k,lt,hit⟩ := before
  let word := answer (tailEntry w.sk m) w.h k
  have selected : pick (mark s.pair) word = some p := hit
  have blocked := prior k lt p hit
  have top := reach.fit.2.2.2.1
  obtain ⟨x,trial⟩ := ReturnChoice.Source.ReplayVisits.makeShot top selected m
  have impossible := ReturnChoice.Source.ReplayVisits.blocked_first_no_offer trial top selected blocked
  let F₀ := offerInputs input f
  let data := orderedData d F₀
  have live : (orderedCache d F₀ t).active p := active
  obtain ⟨e,observed⟩ := live.1
  have higher : F₀.higher t p := by
    unfold orderedTable _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed at observed
    obtain ⟨_,ok,_⟩ := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedSome observed
    exact ok.2.1
  obtain ⟨v,pos,eligible⟩ := higher
  have fixed := directFixed data hb Q t
  have bg := reach.firstBackground hb fixed rfl trial
  have paid := (eligible.acrossBank (pos.trans trial.place.symm) bg trial.bank).1
  have atPlace : (orderedCache d F₀ t).active x.p := by
    rwa [trial.place]
  obtain ⟨r,yes⟩ := atPlace.1
  obtain ⟨seek,high⟩ := jointOwnerStartAt_spec input x.p (offerCarry t x.p)
  rw [offerCarry_eq paid] at seek
  have obs : s.ActiveObservation x.p (_root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment.result x .ht0).2.2 :=
    ⟨F₀.start t x.p,input,F₀.higher t x.p,r,seek,high,yes,
      orderedExamined d F₀ hb Q t x.p atPlace yes⟩
  exact impossible (reach.activeFirst hb fixed trial paid obs)

theorem shared_active_prefix {B : Type} (tag : Member F T a D R → B) (A : B → P → Prop)
    (t : Member F T a D R) :
    let s := issuedSource (sharedData input d f hb Q tag A) hb Q t
    s.PrefixMask D s.menu.active := by
  change (issuedSource (orderedData d (offerInputs input f)) hb Q t).PrefixMask D _
  exact ordered_active_prefix input d f hb Q t

#print axioms ordered_active_prefix
#print axioms shared_active_prefix
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
