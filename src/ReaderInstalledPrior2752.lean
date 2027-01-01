import ReaderInstalledHit2752
import ReaderInstalledRunGrid2752

/-! Supply the prior sign visits from physical orders and ticket sources.
ReaderInstalledProducer2752 §15. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2752.Reader.PM
open CappedWriter (Trial)
open Channel Channel.Live
open Physical (Locator releasedAt isQuarter packed position_inj)
open Uniform2754.Calls.Wire (Position Ring widen)
open _root_.Alias29.U2754.DigestP (Point)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling (Ordinary)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images (request)
open _root_.Alias29.Contest (extend)
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry answer)
open _root_.Alias29.U2752.SignerLog (sub layout_ok size_lt_limit)
open Uniform2752.Loop (baseOf)
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts DigTab msg opening)
open ReaderService (TicketRow Panel)
open CappedWriter (PanelData size)
open _root_.Alias29.Images.FieldTree (Node)
open _root_.Alias29.U2752.Top (root scanFull)
open _root_.Alias29.U2752.Signer.TopTokens (mark)
open _root_.Alias29.U2752.LogCap.BootProof (Returned)
open _root_.Alias29.U2752.SignerLog.Reader.Replay (Witness)
open _root_.Alias29.U2752.Issued.SplitSalt (ask)
open Short2755.Primary.RootGame.Alias29.External (Game config)
open Uniform2752.Digest (pick)
open Uniform2752.Digest.Payment (held)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open _root_.Alias29.U2752.LogCap.BootProof (topAgreement)
open CappedWriter (programs)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ReturnedOffer)
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

def Signing.Physical (r : Signing) (w : Trial Empty) (m : Message) : Prop :=
  (∀ p, w.kept p → OrderAt w m r.pair p) ∧ NumericRows w r.rows m

section
variable {V Ω : Type} {N : ℕ} {D : Finset Query} {B : Draw Ω Empty V N D}
    {ω : {o // B.usable o}} {i j : Half} {w : Trial Empty} {S : Loc → BitVec 256}
    {r : Signing} {d : Menu V} {h : Hash}

theorem Signing.Match.physicalEvidence (x : r.Match d h w B ω i j S)
    (recover : ∀ x s i, ReturnedOffer x s i → TraceHead x s i)
    (point : w.P = point2752)
    (top : evalWithAnswerFn w.h (root scanFull w.sk) = some r.pair)
    (m : Message) (data : r.Physical w m) : r.Evidence w m := by
  have live := orderWitness w m r.pair data.1
  obtain ⟨tree,boot⟩ := (topAgreement w.sk m w.h r.pair top).returned
  have ht : w.P.h = 197 := by rw [point] <;> rfl
  have tok : w.P.T = 75723 := by rw [point] <;> rfl
  exact ⟨live,outputOfNumeric recover (x.install m ht tok top boot live) data.2⟩
end

namespace SignedRow
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]

variable (inside : trialSites a Q ⊆ D)

def PhysicalPrior : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1),
    let w := runTrial rows Q sites back inside z
    let r := (rows (indexAt rows Q sites back ⟨z.1,u⟩)).signing
    ∀ t < w.N, w.Agree t → w.Active t → IsSign w.p w.tree w.x t →
      ∀ m k es rel, Run w.p w.tree w.x t = ((Raw.sign m k,es),rel) → r.Physical w m

theorem priorEvidence (hb : Bank.book ⊆ D) (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (recover : ∀ x s i, ReturnedOffer x s i → TraceHead x s i)
    (data : PhysicalPrior rows Q sites back inside) : PriorEvidence rows Q sites back inside := by
  intro z u w r t lt ag act sign m k es rel node
  let ω : {o // (installedDraw rows Q sites back).usable o} := ⟨z.1,u⟩
  have scan := top ω z.2.1 z.2.2
  have x := runMatch rows Q sites back ω z.2.1 z.2.2 inside hb scan
    (fun m => hb (Bank.included (saltWire (key z.2.1 z.2.2) m).1.1)) messages
  exact x.physicalEvidence recover rfl scan m (data z u t lt ag act sign m k es rel node)

#print axioms priorEvidence
end SignedRow
#print axioms Signing.Match.physicalEvidence
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
