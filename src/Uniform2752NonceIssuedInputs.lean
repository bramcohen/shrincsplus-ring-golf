import Uniform2752NonceMaskOpening
import Uniform2752NonceCatalogProjection

/-! Opening and payload are supplied for one reached output. See NoncePanelPrior2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.Contest (extend footprint)
open _root_.Alias29.U2752.SignerLog (sub)
open Uniform2752.Reader.Program (queryList)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.Contest (machinePrograms)
open _root_.Alias29.U2752
open _root_.Alias29.U2752.SignerLog.CapIssue (packetKey)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)

open Uniform2752.Digest.Payment (held)
open ReaderService (TicketRow)
open _root_.Alias29.U2752.Verifier.Descriptors (profileIndex)

open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (from_result)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.LogCap.BootProof (physicalBootGoal)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Visit)

theorem packAtHalt {w : Trial Empty} {m : Message} {y : Signature size}
    {tab : TicketRow.Table}
    (out : evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y)
    (support : ∀ T, Arrived (tailEntry w.sk m) w.h T → Issued.Halt im T →
      ShrincsGolf.readOutput sub.sizes sub.layout .sign T = y →
      Visit tab (issuedKey w m y) T) :
    (tab (issuedKey w m y)).bind (fun row => row.pack (issuedKey w m y)) = some y := by
  obtain ⟨T,_,_,_,run,halt,buf,_,_⟩ := from_result physicalBootGoal out
  exact (support T run halt buf).result.trans (congrArg some buf)

#print axioms packAtHalt

namespace ReturnChoice.Source
variable {V : Type} {D : Finset Query} {s : Source V} {w : Trial Empty}
    {m : Message} {y : Signature size} {tab : TicketRow.Table}

def CatalogProof (s : Source V) (D : Finset Query) (w : Trial Empty)
    (m : Message) (y : Signature size) (tab : TicketRow.Table) : Prop :=
  let q := issuedKey w m y
  ∃ l : Receipt, l.At s w m q y ∧ Traced l ∧
    ∃ row, tab q = some row ∧
      (l.Matches row q ∨
        ∃ (v : Trial Empty) n z (r : Receipt), s.Fits D v ∧
          evalWithAnswerFn v.h (programs .sign (v.sk,n)) = some z ∧ v.kept (v.place n z) ∧
          q = issuedKey v n z ∧ r.At s v n q z ∧ Traced r ∧ r.Matches row q ∧
          (Traced l → Traced r → l.Shared r → l.Comparisons r))

theorem CatalogProof.pack (proof : s.CatalogProof D w m y tab) :
    (tab (issuedKey w m y)).bind (fun row => row.pack (issuedKey w m y)) = some y := by
  obtain ⟨l,a,tl,row,hit,own|pair⟩ := proof
  · exact own.project a hit
  · obtain ⟨v,n,z,r,_,_,_,_,b,tr,other,cmp⟩ := pair
    exact a.projectCompared b (cmp tl tr) hit other

#print axioms CatalogProof.pack
end ReturnChoice.Source

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]

variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

def IssuedInputs (z : carrier (directRows d hb) Q sites × Half × Half)
    (uz : (installedDraw (directRows d hb) Q sites back).usable z.1) (n : ℕ) : Prop :=
  let rs := directRows d hb
  let w := runTrial rs Q sites back inside z
  let t := indexAt rs Q sites back ⟨z.1,uz⟩
  let r := (rs t).signing
  let s := issuedSource d hb Q t
  w.Agree n → w.Active n → s.Fits D w →
    ∀ m k es rel, Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
    ∀ y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) →
      let f := F (T.key t.val.1.1)
      let p := w.place m y
      r.accepted = BankHistory.acceptedAt f ∧ BankHistory.DispatchCuts w m r.pair y f ∧
      p ∉ f.leaf ∧ p.2 ∉ f.branch ∧ p.2.2 ∉ f.suffix ∧ p.2.2.2 ∉ f.top ∧
      s.CatalogProof D w m y r.rows

theorem issuedOfInputs (messages : ∀ r m, msg r m ∈ D)
    (z : carrier (directRows d hb) Q sites × Half × Half)
    (uz : (installedDraw (directRows d hb) Q sites back).usable z.1) (n : ℕ)
    (inputs : IssuedInputs d hb Q sites back inside z uz n) :
    IssuedService d hb Q sites back inside z uz n := by
  unfold IssuedService
  intro rs w t r s ag act fit m k es rel node y out kept l atKey
  obtain ⟨tag,cuts,leaf,branch,suffix,top,project⟩ := inputs ag act fit m k es rel node y out kept
  have live : held r.accepted (w.place m y) = true := by
    rw [tag]
    exact BankHistory.maskLive leaf branch suffix top
  let ω : {o // (installedDraw rs Q sites back).usable o} := ⟨z.1,uz⟩
  have scan := directScan d hb Q sites back ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  refine ⟨Signing.Match.maskOpening (r := r) (d := s.menu) (h := s.hash)
    (S := s.seed) (B := installedDraw rs Q sites back) (ω := ω) (i := z.2.1) (j := z.2.2)
    (v := w) x rfl rfl rfl fit.2.2.2.1 out tag cuts live,?_⟩
  exact project.pack

def MarkedInputs : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  let base := fun z => (u.index z).1
  let calc := compute (C := PoolReadout.Basis a E) (D := D) PoolReadout.secret
  ∀ (z : carrier rs Q sites × Half × Half) (useZ : B.usable z.1) (i : GridMarks base (lastTableAt B) hb calc tr z)
    (w : VisitWitness (tr z) D (PoolReadout.Basis a E) i.val),
    AtSource base (lastTableAt B) calc tr z w → ∀ s : SourceRow B base tr z w,
    let G := s.g.G
    let F₀ := B.gate ⟨z.1,useZ⟩ z.2.1 z.2.2
    ∀ t < w.stop,
      IssuedInputs d hb Q sites back inside z useZ t ∧
      (∀ addr es, Ask w.old.p w.old.tree w.old.x t addr es →
        ∀ r, G.U.chain r → G.U.uavail es r = F₀.U.uavail es r)

theorem serviceOfInputs (messages : ∀ r m, msg r m ∈ D)
    (inputs : MarkedInputs d hb Q sites back inside u) :
    MarkedService d hb Q sites back inside u := by
  unfold MarkedService
  intro rs B tr base calc z uz i w src s G F₀ t lt
  have pair := inputs z uz i w src s t lt
  exact ⟨issuedOfInputs d hb Q sites back inside messages z uz t pair.1,pair.2⟩

theorem inputsAtDraw [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement d hb Q sites back inside u)
    (links : ReadoutRanks (directRows d hb) Q sites back inside hb u
      (directCache d hb Q sites back inside u agreement))
    (inputs : MarkedInputs d hb Q sites back inside u) :
    AtDraw (directRows d hb) Q sites back inside :=
  serviceAtDraw d hb Q sites back inside u rep messages agreement links
    (serviceOfInputs d hb Q sites back inside u messages inputs)

#print axioms issuedOfInputs
#print axioms serviceOfInputs
#print axioms inputsAtDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
