import Uniform2752NonceMarkedPair

/-! Reached panel service at the actual issued key. See NoncePanelPrior2752 and ShellNonce2752. -/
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

open Short2755.Primary.RootGame.Alias29.External.Projection (opening)
open Short2755.Primary.RootGame.Alias29.External (config)

namespace Signing
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash} {n : ℕ}

theorem issue_advance
    (x : r.Match d h w B ω i j S) (off : r.selector = none)
    (ag : w.Agree n) (act : w.Active n)
    (sign : IsSign w.p w.tree w.x n)
    (supply : ∀ m k es rel,
      Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
      ∀ z, evalWithAnswerFn w.h (CappedWriter.programs .sign (w.sk,m)) = some z →
        w.kept (w.place m z) →
        opening (config r.game) (starts r.salt) (r.digest d h) m =
          some (issuedKey w m z) ∧
        (r.rows (issuedKey w m z)).bind
          (fun row => row.pack (issuedKey w m z)) = some z) :
    w.Agree (n+1) := by
  obtain ⟨m,k,es,rel,node⟩ := sign
  obtain ⟨z,out,kept⟩ := act m k es rel node
  obtain ⟨op,packed⟩ := supply m k es rel node z out kept
  apply trialNext w ag
  rw [node]
  apply (LogStep.sign_step CappedWriter.programs w.sk w.h w.p w.tree w.x m k es rel).mpr
  refine Eq.trans ?_ out.symm
  rw [x.grid.service,gridServiceP,← B.hd ω i j,x.row.layer]
  change r.reply d h m = some z
  rw [reply,off]
  change r.issue d h m = some z
  rw [issue,op]
  exact packed

#print axioms issue_advance
end Signing

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]

variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

def issuedSource (t : Member F T a D R) : ReturnChoice.Source Supplier.Var :=
  let rs := directRows d hb
  let r := rs t
  ⟨(compiled rs Q t).menu,r.seed,ordinaryHash t,t.val.2.1.1,r.signing.salt,r.signing.pair⟩

def IssuedService (z : carrier (directRows d hb) Q sites × Half × Half)
    (uz : (installedDraw (directRows d hb) Q sites back).usable z.1) (n : ℕ) : Prop :=
  let rs := directRows d hb
  let w := runTrial rs Q sites back inside z
  let t := indexAt rs Q sites back ⟨z.1,uz⟩
  let r := (rs t).signing
  let s := issuedSource d hb Q t
  w.Agree n → w.Active n → s.Fits D w →
    ∀ m k es rel, Run w.p w.tree w.x n = ((Raw.sign m k,es),rel) →
    ∀ y, evalWithAnswerFn w.h (programs .sign (w.sk,m)) = some y →
    w.kept (w.place m y) → ∀ l : ReturnChoice.Source.Receipt,
    l.At s w m (issuedKey w m y) y →
      opening (config r.game) (starts r.salt) (r.digest s.menu s.hash) m =
        some (issuedKey w m y) ∧
      (r.rows (issuedKey w m y)).bind (fun row => row.pack (issuedKey w m y)) = some y

theorem issuedStep (messages : ∀ r m, msg r m ∈ D)
    (z : carrier (directRows d hb) Q sites × Half × Half)
    (uz : (installedDraw (directRows d hb) Q sites back).usable z.1) (n : ℕ)
    (service : IssuedService d hb Q sites back inside z uz n) :
    let w := runTrial (directRows d hb) Q sites back inside z
    w.Agree n → w.Active n → IsSign w.p w.tree w.x n → w.Agree (n+1) := by
  intro w ag act sign
  let rs := directRows d hb
  let ω : {o // (installedDraw rs Q sites back).usable o} := ⟨z.1,uz⟩
  let t := indexAt rs Q sites back ω
  let s := issuedSource d hb Q t
  have scan := directScan d hb Q sites back ω z.2.1 z.2.2
  have x := runMatch rs Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  have fit : s.Fits D w :=
    s.fitted (r := (rs t).signing) (w := w) (B := installedDraw rs Q sites back)
      (ω := ω) (i := z.2.1) (j := z.2.2) x rfl rfl
      (installedCoeff rs Q sites back ω z.2.1 z.2.2) (activeTop act sign scan)
  refine Signing.issue_advance (r := (rs t).signing) (d := s.menu) (h := s.hash)
    (S := s.seed) (B := installedDraw rs Q sites back) (ω := ω) (i := z.2.1) (j := z.2.2)
    (w := w) x rfl ag act sign ?_
  intro m k es rel node y out kept
  obtain ⟨l,atKey⟩ := ReturnChoice.Source.receiptOf fit out
  exact service ag act fit m k es rel node y out kept l atKey

def MarkedService : Prop :=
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
      IssuedService d hb Q sites back inside z useZ t ∧
      (∀ addr es, Ask w.old.p w.old.tree w.old.x t addr es →
        ∀ r, G.U.chain r → G.U.uavail es r = F₀.U.uavail es r)

theorem serviceLaunch (messages : ∀ r m, msg r m ∈ D)
    (service : MarkedService d hb Q sites back inside u) :
    MarkedLaunch d hb Q sites back inside u := by
  unfold MarkedLaunch
  intro rs B tr base calc z uz i w src s G F₀ t lt
  have pair := service z uz i w src s t lt
  exact ⟨issuedStep d hb Q sites back inside messages z uz t pair.1,pair.2⟩

theorem serviceAtDraw [Fintype E] [Nonempty R] {keys : ProbComp J}
    (rep : T.Represents keys) (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement d hb Q sites back inside u)
    (links : ReadoutRanks (directRows d hb) Q sites back inside hb u
      (directCache d hb Q sites back inside u agreement))
    (service : MarkedService d hb Q sites back inside u) :
    AtDraw (directRows d hb) Q sites back inside :=
  markedAtDraw d hb Q sites back inside u rep messages agreement links
    (serviceLaunch d hb Q sites back inside u messages service)

#print axioms issuedStep
#print axioms serviceLaunch
#print axioms serviceAtDraw
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
