import ReaderPaidOwnerWords2752
import ReaderSharedIssued2752

/-! Both tests are applied to the actual shared draw. See ReaderPaidTestsAtDraw2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (Trial size)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.FitsCert (P)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752 (legacy2752)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.LogCap.BootProof (physicalLaunchGoal)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Isolated (focusedEntry)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid LocalSeek)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.Digest (pick)
open _root_.Uniform2752.Reuse.Mask.LogRows (decisions Uo₀ acceptedAt_decisions)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase CanonicalUpperTable PaidOwnerWords paidOwnerHash canonicalOwnerCarry
   paidOwnerExit_of_observed blockedPaidRejected)
open ReturnChoice.Source (RingBackground winnerOf firstVector)
open ReturnChoice.Source.ReplayVisits (makeShot blocked_first_no_offer)
open Count (vectorAt physicalZeros Snapshot)
open BankHistory (acceptedAt picked)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4400000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] Bank.book

variable {J Z B : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ) (tag : Member F T a D R → B) (A : B → P → Prop)
    (Y : Member F T a D R → D → Ans)

local notation "shared" => sharedData input d f hb Q tag A
local notation "atMember" => issuedSource shared hb Q
local notation "calls" => paidBase hb input
local notation "offer" => offerInputs input f

structure PaidDrawCoordinates : Prop where
  mask : ∀ t, A (tag t) = acceptedAt (decisions hb calls (Y t))
  upper : ∀ t (x : Paid), RingBackground (atMember t).raw (atMember t).hash x →
    CanonicalUpperTable hb (atMember t).raw (atMember t).hash x (Y t)
  words : ∀ t p, PaidOwnerWords p (ordinaryZeros (atMember t).seed (atMember t).hash p)
    (atMember t).hash (paidOwnerHash p (Y t))
  seek : ∀ p (c : Fin (newCT 0)), LocalSeek p c.val (focusedEntry input p c)
  high : ∀ p (c : Fin (newCT 0)),
    _root_.Alias29.U2752.Signer.Scan.Stores.Menu.High (initialState legacy2752 .sign input) (focusedEntry input p c)
  start : ∀ t p (c : Fin (newCT 0)), (offerCarry t p).val = c.val →
    offer.start t p = focusedEntry input p c

variable (coord : PaidDrawCoordinates input d f hb Q tag A Y)

include coord in
private theorem winningMask {t : Member F T a D R} {w : Trial Empty} {m : Message}
    {y : Signature size} (reach : (atMember t).Reached D w m y) :
    acceptedAt (decisions hb calls (Y t)) (w.place m y) := by
  obtain ⟨l,atKey,_,_,_⟩ := reach.producePaid
  have fixed := directFixed shared hb Q t
  have eligible := atKey.eligiblePaid reach hb fixed rfl
  have bg : RingBackground (atMember t).raw (atMember t).hash l.x := eligible.2
  obtain ⟨d₀,w₀,v,launch,cut⟩ := eligible.1
  obtain ⟨topPass,suffixPass,branchPass,_,carry⟩ :=
    canonicalOwnerCarry hb (Y t) input launch bg (coord.upper t l.x bg) cut
  let p := l.x.p
  let c := ((Uo₀ hb calls).t p (Y t)).2
  have value : (offerCarry t p).val = c.val := (offerCarry_eq eligible).trans carry.symm
  have start := coord.start t p c value
  have live : (orderedCache d offer t).active p := atKey.active reach
  obtain ⟨e,entry⟩ := live.1
  have observed : _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p (ordinaryZeros (atMember t).seed (atMember t).hash p)
      (atMember t).hash (offer.start t p) (offer.higher t p) = some e := entry
  rw [start] at observed
  have exit := paidOwnerExit_of_observed hb input (Y t) (coord.words t p) observed
  have accepted := (acceptedAt_decisions hb calls p (Y t)).mpr ⟨topPass,suffixPass,branchPass,exit⟩
  exact atKey.place ▸ accepted

variable (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

include coord in
theorem sharedTests_of_paidCoordinates :
    SharedTestsAtDraw input d f hb Q tag A sites back inside := by
  intro dataAt rs Bdraw z ok t r w s n inRange agrees active sign m k es rel node y reach
  obtain ⟨i,hi,salt,hit,past,_⟩ := winnerOf reach.fit reach.out
  have mask : r.accepted = acceptedAt (decisions hb calls (Y t)) := coord.mask t
  rw [mask]
  refine ⟨i,hi,salt,hit,past,winningMask input d f hb Q tag A Y coord reach,?_⟩
  intro j lt p pickedAt
  have before : s.Before D p := ⟨w,m,y,reach,i,hi,salt,hit,past,j,lt,pickedAt⟩
  have off : ¬ (rs t).menu.active p :=
    (shared_active_prefix input d f hb Q tag A t).2 p before
  let word := answer (tailEntry w.sk m) w.h j
  have selected : pick (mark s.pair) word = some p := pickedAt
  have blocked := past j lt p pickedAt
  have top := reach.fit.2.2.2.1
  obtain ⟨x,trial⟩ := makeShot top selected m
  have noOffer := blocked_first_no_offer trial top selected blocked
  have fixed := directFixed shared hb Q t
  have bg := reach.firstBackground hb fixed rfl trial
  obtain ⟨d₀,w₀,_,_,steps,_,_,launch⟩ := physicalLaunchGoal x trial.bank
  let c := ((Uo₀ hb calls).t x.p (Y t)).2
  have ordinary := directInactiveVectorAtDraw shared hb Q sites back inside z ok p off
  have vec : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h =
      vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) (paidOwnerHash x.p (Y t)) := by
    rw [trial.key,trial.hash,trial.place]
    exact (firstVector w.sk m w.h word p).trans (ordinary.trans (coord.words t p).vector.symm)
  have pub : ∀ q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p q → paidOwnerHash x.p (Y t) q = x.h q :=
    fun q h => ((coord.words t x.p).publicWord q h).trans (bg.2.2.2 q h.1).symm
  have reject := blockedPaidRejected hb input (Y t) launch (.steps steps (.next rfl))
    bg (coord.upper t x bg) noOffer (coord.seek x.p c) (coord.high x.p c) vec pub
  exact trial.place ▸ reject

include coord in
theorem issuedEvidence_of_paidCoordinates (messages : ∀ r m, msg r m ∈ D)
    (compare : SharedKeyBytes input d f hb Q tag) :
    IssuedEvidence (directRows shared hb) Q sites back inside :=
  issuedEvidence_of_sharedTests input d f hb Q tag A sites back inside messages compare
    (sharedTests_of_paidCoordinates input d f hb Q tag A Y coord sites back inside)

#print axioms sharedTests_of_paidCoordinates
#print axioms issuedEvidence_of_paidCoordinates
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
