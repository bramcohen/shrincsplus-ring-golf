import Uniform2752NoncePaidInactive
import ReaderInstalledRunGrid2752

/-! NonceOfferIssuedEvidence2752. The reached mask obligation remains explicit. -/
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
open Uniform2752.Digest.Payment (held)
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

def OfferMaskAtDraw : Prop :=
  let data := paidOrderedData d (offerInputs input f) hb Q
  let rs := directRows data hb
  let B := installedDraw rs Q sites back
  ∀ (z : carrier rs Q sites × Half × Half) (ok : B.usable z.1),
    let t := indexAt rs Q sites back ⟨z.1,ok⟩
    let r := (rs t).signing
    let w := runTrial rs Q sites back inside z
    let s := issuedSource data hb Q t
    ∀ n < w.N, w.Agree n → w.Active n → IsSign w.p w.tree w.x n →
      ∀ m k es rel, Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
      ∀ y, s.Reached D w m y →
        let mask := F (T.key t.val.1.1)
        let p := w.place m y
        r.accepted = BankHistory.acceptedAt mask ∧ BankHistory.DispatchCuts w m r.pair y mask ∧
        p ∉ mask.leaf ∧ p.2 ∉ mask.branch ∧ p.2.2 ∉ mask.suffix ∧ p.2.2.2 ∉ mask.top

theorem issuedEvidence_of_offer (messages : ∀ r m, msg r m ∈ D)
    (mask : OfferMaskAtDraw input d f hb Q sites back inside) :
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
  obtain ⟨tag,cuts,leaf,branch,suffix,top⟩ :=
    mask z ok n lt ag act sign m k es rel node y reach
  have live : held r.accepted (w.place m y) = true := by
    change r.accepted = _ at tag
    rw [tag]
    exact BankHistory.maskLive leaf branch suffix top
  refine ⟨Signing.Match.maskOpening (r := r) (d := s.menu) (h := s.hash)
    (S := s.seed) (B := B) (ω := ω) (i := z.2.1) (j := z.2.2)
    (v := w) x rfl rfl rfl fit.2.2.2.1 out tag cuts live,?_⟩
  have start : ReachedStart d F₀ hb Q t := reachedStart_offer input d F₀ hb Q t
  exact (orderedCatalog d F₀ hb Q t start reach).pack

#print axioms issuedEvidence_of_offer
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
