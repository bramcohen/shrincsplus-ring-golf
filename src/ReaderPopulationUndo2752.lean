import ReaderIssuedUndoMask2752
import Uniform2752NonceWinnerRanks
import Uniform2752NonceTapePolicy

/-! ReaderPopulationUndo2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg Coins)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (undoKeep undo_prefixMask)
open PopulationScope (domain bank sites trials messages)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} (a : Adversary size) (Q : ℕ) {R : Type} [Fintype R]
    [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a (domain a Q) R))
    (f : OwnerInputs (Member F T a (domain a Q) R))

variable (policy : RawTable → Coins → History size → Query → Bool)

abbrev inverseOrdered :=
  paidOrderedData (undoData a Q input (withTapePolicy d policy) f)
    (offerInputs input f) (bank a Q) Q

variable (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q))
    {E : Type} [Fintype E]
    (u : PoolReadout (installedDraw (directRows (inverseOrdered a Q input d f policy) (bank a Q))
      Q (sites a Q) back) a (sites a Q) E)

theorem inverseIssued :
    IssuedEvidence (directRows (inverseOrdered a Q input d f policy) (bank a Q))
      Q (sites a Q) back (trials a Q) :=
  issuedEvidence_of_undoMask a Q input (withTapePolicy d policy) f back

theorem inverseAgreement :
    DirectAgreement (inverseOrdered a Q input d f policy) (bank a Q) Q (sites a Q)
      back (trials a Q) u :=
  offerAgreement input (inverseOrdered a Q input d f policy) f (bank a Q) Q
    (sites a Q) back (trials a Q) u (messages a Q)

open Physical in
theorem inverseRankEvidence :
    let data := inverseOrdered a Q input d f policy
    let rs := directRows data (bank a Q)
    RankEvidence rs Q (sites a Q) back (trials a Q)
      (A := fun _ : PoolReadout.Basis a E => Tab (domain a Q)) (Aux := fun _ _ => Unit)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q) PoolReadout.secret
      (directCache data (bank a Q) Q (sites a Q) back (trials a Q) u
        (inverseAgreement a Q input d f policy back u)) := by
  intro data rs
  let F₀ := offerInputs input f
  have agreement := inverseAgreement a Q input d f policy back u
  have installed := paidInactiveSuccess input (undoData a Q input (withTapePolicy d policy) f)
    f (bank a Q) Q (sites a Q) back (trials a Q)
  have inactive : InactiveOffers data (bank a Q) Q (sites a Q) back (trials a Q) :=
    orderedInactive data F₀ (bank a Q) Q (sites a Q) back (trials a Q) installed
  refine ranksOfPhysical rs Q (sites a Q) back (trials a Q)
    (A := fun _ : PoolReadout.Basis a E => Tab (domain a Q)) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q) PoolReadout.secret
    u.destinationAt u.secretAt (directCache data (bank a Q) Q (sites a Q) back (trials a Q)
      u agreement) ?_
  intro z ok p t w offered
  have success : (data.cache t).success p := by
    by_cases live : (data.cache t).active p
    · exact live.1
    · exact inactive z ok p live offered
  exact ⟨success,orderedPhysicalExtract data F₀ (bank a Q) Q (sites a Q) back
    (trials a Q) z ok p success⟩

theorem inverseUpper :
    let W := inverseOrdered a Q input d f policy
    UpperRows (directRows W (bank a Q)) Q (sites a Q) back (fun z => (u.index z).1)
      (preBasis PoolReadout.raw (fun c => policy (PoolReadout.raw c) (PoolReadout.tape c))) := by
  intro W
  let hb := bank a Q
  let rs := directRows W hb
  let b := fun z => (u.index z).1
  let L := fun c : PoolReadout.Basis a E => policy (PoolReadout.raw c) (PoolReadout.tape c)
  apply fromColumns rs Q (sites a Q) back b hb PoolReadout.raw L
  apply beforeSource (directSource W) hb Q (sites a Q) back b PoolReadout.raw L
  intro z ok t
  have h := directRaw W hb Q (sites a Q) back u z ok
  have coins : coinAt T a (domain a Q) R t.val = PoolReadout.tape (u.index z).1 :=
    (memberTape rs Q (sites a Q) back z ok).trans (u.tapeAt z)
  refine ⟨h,?_⟩
  change policy t.val.2.1.1 (coinAt T a (domain a Q) R t.val) =
    policy (PoolReadout.raw (u.index z).1) (PoolReadout.tape (u.index z).1)
  have raw : t.val.2.1.1 = PoolReadout.raw (u.index z).1 := h
  rw [raw,coins]

#print axioms inverseIssued
#print axioms inverseAgreement
#print axioms inverseRankEvidence
#print axioms inverseUpper
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
