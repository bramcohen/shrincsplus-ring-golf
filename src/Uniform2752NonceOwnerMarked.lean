import Uniform2752NonceEarlierIssue
import Uniform2752NonceOwnerOrdered

/-! See ReaderOwnerMarked2752. -/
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

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (d : DirectData (Member F T a D R)) (f : OwnerInputs (Member F T a D R))
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
variable [MemberTab (Member F T a D R) D]

abbrev paidOrderedData := withReachedCatalogBy (orderedData d f) hb Q ReturnChoice.Source.paidReceipt
abbrev paidOrderedRows := directRows (paidOrderedData d f hb Q) hb

variable (u : PoolReadout (installedDraw (paidOrderedRows d f hb Q) Q sites back) a sites E)

def PaidOrderedInputs : Prop :=
  let rs := paidOrderedRows d f hb Q
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  let base := fun z => (u.index z).1
  let calc := compute (C := PoolReadout.Basis a E) (D := D) PoolReadout.secret
  ∀ (z : carrier rs Q sites × Half × Half) (uz : B.usable z.1)
    (i : GridMarks base (lastTableAt B) hb calc tr z)
    (w : VisitWitness (tr z) D (PoolReadout.Basis a E) i.val),
    AtSource base (lastTableAt B) calc tr z w → ∀ s : SourceRow B base tr z w,
    let G := s.g.G
    let H := B.gate ⟨z.1,uz⟩ z.2.1 z.2.2
    let t := indexAt rs Q sites back ⟨z.1,uz⟩
    let r := (rs t).signing
    let b := issuedSource (orderedData d f) hb Q t
    let v := tr z
    ∃ L R : IssueGrant, ∀ n < w.stop,
      (∀ addr es, Ask w.old.p w.old.tree w.old.x n addr es →
        ∀ q, G.U.chain q → PriorGrants w n es q L R (G.U.uavail es q) (H.U.uavail es q)) ∧
      (∀ m k es rel, Run v.p v.tree v.x n = ((Raw.sign m k,es),rel) →
        ∀ y, b.Reached D v m y → v.Agree n → v.Active n →
        let mask := F (T.key t.val.1.1)
        let p := v.place m y
        r.accepted = BankHistory.acceptedAt mask ∧ BankHistory.DispatchCuts v m r.pair y mask ∧
        p ∉ mask.leaf ∧ p.2 ∉ mask.branch ∧ p.2.2 ∉ mask.suffix ∧ p.2.2.2 ∉ mask.top ∧
        ReachedStart d f hb Q t)

theorem paidOrderedInputs (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement (paidOrderedData d f hb Q) hb Q sites back inside u)
    (h : PaidOrderedInputs d f hb Q sites back inside u) :
    MarkedInputs (paidOrderedData d f hb Q) hb Q sites back inside u := by
  unfold MarkedInputs
  intro rs B tr base calc z uz i w src s G H n lt
  obtain ⟨L,R₀,supply⟩ := h z uz i w src s
  have pair := supply n lt
  have prior : ∀ addr es, Ask w.old.p w.old.tree w.old.x n addr es →
      ∀ q, G.U.chain q → G.U.uavail es q = H.U.uavail es q := by
    intro addr es ask q chain
    obtain ⟨_,j,_,_,le,first,_⟩ := src.2
    have point : w.old.P = (tr z).P := by rw [s.old] <;> rfl
    have active := (markedTransfer (paidOrderedData d f hb Q) hb Q sites back inside u
      agreement z uz i.val messages w s).1
    exact priorAvailability w point active le first lt ask (pair.1 addr es ask q chain)
  refine ⟨?_,prior⟩
  unfold IssuedInputs
  intro rows v t r b ag act fit m k es rel node y out kept
  have reach : (issuedSource (orderedData d f) hb Q t).Reached D v m y :=
    ⟨fit,⟨n,k,es,rel,ag,act,node⟩,out,kept⟩
  obtain ⟨tag,cuts,l,j,c,o,start⟩ := pair.2 m k es rel node y reach ag act
  exact ⟨tag,cuts,l,j,c,o,orderedCatalog d f hb Q t start reach⟩

theorem paidOrderedAtDraw [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement (paidOrderedData d f hb Q) hb Q sites back inside u)
    (links : ReadoutRanks (paidOrderedRows d f hb Q) Q sites back inside hb u
      (directCache (paidOrderedData d f hb Q) hb Q sites back inside u agreement))
    (h : PaidOrderedInputs d f hb Q sites back inside u) :
    AtDraw (paidOrderedRows d f hb Q) Q sites back inside :=
  inputsAtDraw (paidOrderedData d f hb Q) hb Q sites back inside u rep messages agreement links
    (paidOrderedInputs d f hb Q sites back inside u messages agreement h)

#print axioms paidOrderedAtDraw
#print axioms paidOrderedInputs
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
