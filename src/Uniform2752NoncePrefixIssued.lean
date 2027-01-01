import Uniform2752NoncePrefixMask

/-! NoncePrefixMask2752. The common mask condition is explicit. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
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
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    [MemberTab (Member F T a D R) D]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D)

theorem issuedEvidence_of_prefixMask (messages : ∀ r m, msg r m ∈ D)
    (mask : ∀ t, (issuedSource (paidOrderedData d (offerInputs input f) hb Q) hb Q t).PrefixMask D
      (paidOrderedRows d (offerInputs input f) hb Q t).signing.accepted) :
    IssuedEvidence (paidOrderedRows d (offerInputs input f) hb Q) Q sites back inside := by
  let F₀ := offerInputs input f
  let data := paidOrderedData d F₀ hb Q
  let rs := directRows data hb
  let B := installedDraw rs Q sites back
  intro z ok
  let ω : {o // B.usable o} := ⟨z.1,ok⟩
  let t := indexAt rs Q sites back ω
  let r := (rs t).signing
  let w := runTrial rs Q sites back inside z
  let s := issuedSource data hb Q t
  refine ⟨rfl,?_⟩
  intro n lt ag act sign
  have scan := directScan data hb Q sites back ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have fit : s.Fits D w := ReturnChoice.Source.fitted (s := s) x rfl rfl
    (installedCoeff rs Q sites back ω z.2.1 z.2.2) (activeTop act sign scan)
  intro m k es rel node y out kept
  have reach : s.Reached D w m y := ⟨fit,⟨n,k,es,rel,ag,act,node⟩,out,kept⟩
  refine ⟨reach.prefixOpening (r := r) (B := B) (ω := ω) (a := z.2.1) (b := z.2.2)
    x rfl rfl (mask t),?_⟩
  have start : ReachedStart d F₀ hb Q t := reachedStart_offer input d F₀ hb Q t
  exact (orderedCatalog d F₀ hb Q t start reach).pack

#print axioms issuedEvidence_of_prefixMask
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
