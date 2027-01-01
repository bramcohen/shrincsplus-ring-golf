import Uniform2752NonceLiveAgreement

/-! On an inactive leaf every rank replays. Active leaves use just their visits.
See NonceCount2752.md. -/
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
    (rows : Member F T a D R → SignedRow Supplier.Var) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)

def LiveVisits : Prop :=
  ∀ (t : Member F T a D R) (p : P), (rows t).menu.active p →
    ∀ yes : (ordinaryVector rows t).success p, ∀ o j i, yes.choose.2.2.present o j i →
      ExaminedRank (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t)) p o j i

theorem replayAt (hb : Bank.book ⊆ D) (visit : LiveVisits rows Q)
    (recLeaf : ∀ (t : Member F T a D R) (p : P), ¬ (rows t).menu.active p →
      RecordsLeaf (rows t).menu p)
    (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1)
    (p : P) :
    ReplayLive (ordinaryVector rows (indexAt rows Q sites back ⟨z.1,u⟩)) p
      (key z.2.1 z.2.2) (runTrial rows Q sites back inside z).h := by
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let G := B.gate ω z.2.1 z.2.2
  have attach : Attached (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t))
      (key z.2.1 z.2.2) G :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  have keep : Keeps G D (runTrial rows Q sites back inside z).h := lastKeeps B ω z.2.1 z.2.2
  intro yes o j i hi k
  by_cases active : (rows t).menu.active p
  · exact examinedVector attach keep hb (visit t p active yes o j i hi) k
  · have off : ¬ (compiled rows Q t).menu.active p := active
    have eq := inactiveVector attach keep hb off (recLeaf t p active)
    exact congrArg (fun f : MenuRisk.Width.Labels (Count.width p) Count.Alphabet =>
      f o j k i) eq

#print axioms replayAt
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
