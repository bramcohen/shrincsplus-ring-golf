import ReaderSharedIssued2752
import Uniform2752NonceWinnerRelease
import Uniform2752NoncePoolFields

/-! Assemble the installed draw with its shared receipt catalog. See ReaderJointCarrier2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (deterministic_normalized_observation)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

variable {J Z B : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ) (tag : Member F T a D R → B) (A : B → P → Prop)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

local notation "shared" => sharedData input d f hb Q tag A
local notation "rows" => directRows shared hb

theorem sharedData_ordered : orderedData shared (offerInputs input f) = shared := rfl

theorem sharedAtDrawOfRelease {E : Type} [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (issued : IssuedEvidence rows Q sites back inside)
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)
    (release : ChainReleaseLocal shared hb Q sites back inside u) :
    AtDraw rows Q sites back inside := by
  have agreement : DirectAgreement shared hb Q sites back inside u :=
    offerAgreement input shared f hb Q sites back inside u messages
  have loc := (cacheLocal_iff_release shared hb Q sites back inside u agreement).mpr release
  let ev := directCache shared hb Q sites back inside u agreement
  have grid : ReadoutGrid rows Q sites back inside hb u :=
    cacheGrid rows Q sites back inside (fun z => (u.index z).1) hb messages
      (directScan shared hb Q sites back)
      (_root_.Uniform2752.Reader.PM.destination PoolReadout.split PoolReadout.identity PoolReadout.shuffle
        PoolReadout.seed (PoolReadout.cover sites) PoolReadout.raw u.index)
      PoolReadout.secret u.destinationAt u.secretAt u.commonCoins loc issued
  have offers : InactiveOffers shared hb Q sites back inside :=
    orderedInactive shared (offerInputs input f) hb Q sites back inside
      (inactiveSuccessOfObservation input shared f hb Q sites back inside
        (deterministic_normalized_observation input))
  have links : ReadoutRanks rows Q sites back inside hb u ev :=
    orderedRanks shared (offerInputs input f) hb Q sites back inside u agreement offers
  exact atReadout rows Q sites back inside hb u rep ev links grid

theorem sharedRelease_of_tape {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw rows Q sites back) a sites E)
    {policy : RawTable → Coins → History size → Query → Bool}
    (factor : ∀ t, d.release t = policy t.val.2.1.1 (coinAt T a D R t.val)) :
    ChainReleaseLocal shared hb Q sites back inside u := by
  unfold ChainReleaseLocal
  intro rs Ddraw tr y z uy uz p same _ l r q _ es
  let t := indexAt rows Q sites back ⟨y.1, uy⟩
  let v := indexAt rows Q sites back ⟨z.1, uz⟩
  have raw : t.val.2.1.1 = v.val.2.1.1 :=
    (directRaw shared hb Q sites back u y uy).trans
      ((congrArg PoolReadout.raw same).trans (directRaw shared hb Q sites back u z uz).symm)
  have tape : coinAt T a D R t.val = coinAt T a D R v.val :=
    ((memberTape rows Q sites back y uy).trans (u.tapeAt y)).trans
      ((congrArg PoolReadout.tape same).trans
        ((memberTape rows Q sites back z uz).trans (u.tapeAt z)).symm)
  change d.release t es q = d.release v es q
  rw [factor t, factor v, raw, tape]

#print axioms sharedRelease_of_tape
#print axioms sharedData_ordered
#print axioms sharedAtDrawOfRelease
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
