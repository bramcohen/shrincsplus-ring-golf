import Uniform2752NonceWinnerRanks
import Uniform2752NonceEarlierIssue

/-! NonceWinnerPrior2752. -/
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

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
variable [MemberTab (Member F T a D R) D]

variable (d : DirectData (Member F T a D R)) (hb : Bank.book ⊆ D)
    (Q : ℕ) (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
    (inside : trialSites a Q ⊆ D) {E : Type}
    (u : PoolReadout (installedDraw (directRows d hb) Q sites back) a sites E)

def PriorRelease : Prop :=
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
    ∀ n < w.stop, ∀ addr es, Ask w.old.p w.old.tree w.old.x n addr es →
      ∀ q, G.U.chain q → ∃ L R : IssueGrant,
        PriorGrants w n es q L R (G.U.uavail es q) (F₀.U.uavail es q)

theorem launchOfPrior (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement d hb Q sites back inside u)
    (issued : IssuedEvidence (directRows d hb) Q sites back inside)
    (prior : PriorRelease d hb Q sites back inside u) :
    MarkedLaunch d hb Q sites back inside u := by
  unfold MarkedLaunch
  intro rs B tr base calc z uz i w src s G H n lt
  constructor
  · exact advance rs Q sites back inside hb messages (directScan d hb Q sites back)
      issued z uz n (lt_trans lt src.1)
  · intro addr es ask q chain
    obtain ⟨L,R₀,bits⟩ := prior z uz i w src s n lt addr es ask q chain
    obtain ⟨_,j,_,_,le,first,_⟩ := src.2
    have point : w.old.P = (tr z).P := by rw [s.old] <;> rfl
    have active := (markedTransfer d hb Q sites back inside u agreement z uz i.val messages w s).1
    exact priorAvailability w point active le first lt ask bits

def KeptHistory (v : Trial Empty) (es : History size) : Prop :=
  ∀ m y, Event.issue m (some y) ∈ es →
    evalWithAnswerFn v.h (programs .sign (v.sk,m)) = some y ∧ v.kept (v.place m y)

def GrantsOnKept (K : PoolReadout.Basis a E → IssueGrant) : Prop :=
  let rs := directRows d hb
  let B := installedDraw rs Q sites back
  let tr := runTrial rs Q sites back inside
  ∀ (z : carrier rs Q sites × Half × Half) (ok : B.usable z.1),
    let G := B.gate ⟨z.1,ok⟩ z.2.1 z.2.2
    ∀ es, KeptHistory (tr z) es → ∀ q, G.U.chain q →
      (G.U.uavail es q = true ↔ ∃ m y, Event.issue m (some y) ∈ es ∧ K (u.index z).1 m y q)

theorem priorOfKept (messages : ∀ r m, msg r m ∈ D)
    (agreement : DirectAgreement d hb Q sites back inside u)
    (K : PoolReadout.Basis a E → IssueGrant) (grant : GrantsOnKept d hb Q sites back inside u K) :
    PriorRelease d hb Q sites back inside u := by
  unfold PriorRelease
  intro rs B tr base calc z uz i w src s G H n lt addr es ask q chain
  obtain ⟨_,j,_,_,le,first,_⟩ := src.2
  have point : w.old.P = (tr z).P := by rw [s.old] <;> rfl
  have active := (markedTransfer d hb Q sites back inside u agreement z uz i.val messages w s).1
  have earlier (m : Message) (y : Signature size) (mem : Event.issue m (some y) ∈ es) :=
    earlierIssue w point active le first lt ask mem
  have old : KeptHistory (tr s.y) es := by
    rw [← s.old]
    exact fun m y mem => ⟨(earlier m y mem).old,(earlier m y mem).kept⟩
  have target : KeptHistory (tr z) es :=
    fun m y mem => ⟨(earlier m y mem).target,(earlier m y mem).live⟩
  have gate : G = B.gate ⟨s.y.1,s.useRow⟩ s.y.2.1 s.y.2.2 := s.actual
  rw [gate] at chain ⊢
  refine ⟨K (base s.y),K (base z),grant s.y s.useRow es old q chain,
    grant z uz es target q chain,?_⟩
  intro m y _ _
  rw [show base s.y = base z from s.same]

#print axioms launchOfPrior
#print axioms priorOfKept
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
