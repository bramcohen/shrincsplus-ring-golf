import Uniform2752NonceVectorSource
/-! See NonceCount2752.md and NonceRun2752.md. -/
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
    (input : Member F T a D R → MenuSource)
variable [MemberTab (Member F T a D R) D]
    (req : ∀ t, VectorRequests (initialVector input t)) (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)

variable {C : Type} (inside : trialSites a Q ⊆ D)
open Physical
variable {L W : Type} [Fintype (carrier (sourceRows (vectorSource input req) hb) Q sites)] [Fintype C] [Fintype L] [Fintype W]
    {A : C → Type} [∀ b, Fintype (A b)] [∀ b, Nonempty (A b)]
    {Aux : C → L → Type} [∀ b k, Fintype (Aux b k)]
    (splitAt : ∀ b k, W ≃ A b × Aux b k) (perm : ∀ b, L → Equiv.Perm (A b))
    (ψ : ∀ b, Tab D ≃ L × A b)
    (sd : C → BitVec 128) (cover : ∀ b l, request (sd b) l ∈ D) (r : C → RawTable)
    (idx : ((carrier (sourceRows (vectorSource input req) hb) Q sites) × Half × Half) ≃ C × L × W)


theorem vectorPopulation
    (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt (sourceRows (vectorSource input req) hb) Q sites back ω i j)
    (secret : C → SecretKey)
    (dest : ∀ y, destination splitAt perm ψ sd cover r idx y = lastTableAt (installedDraw (sourceRows (vectorSource input req) hb) Q sites back) y)
    (keyAt : ∀ y, secret (idx y).1 = key y.2.1 y.2.2)
    (coins : ∀ y z, (idx y).1 = (idx z).1 →
      (installedDraw (sourceRows (vectorSource input req) hb) Q sites back).coins y.1 = (installedDraw (sourceRows (vectorSource input req) hb) Q sites back).coins z.1)
    (release : C → History size → Query → Bool)
    (info : SourceData (vectorSource input req) hb Q sites back inside (fun z => (idx z).1) r release)
    (data : IssuedEvidence (sourceRows (vectorSource input req) hb) Q sites back inside)
    (ε : ℚ) (size : (Fintype.card {o // ¬ (installedDraw (sourceRows (vectorSource input req) hb) Q sites back).usable o} : ℚ) = ε * Fintype.card (carrier (sourceRows (vectorSource input req) hb) Q sites)) :
    let π := projection splitAt perm ψ sd cover r idx hb (compute secret)
    let Kc := places π (marked π (clearIssue (runTrial (sourceRows (vectorSource input req) hb) Q sites back inside)))
    (∑ o, ∑ u, ∑ s, ind (((runTrial (sourceRows (vectorSource input req) hb) Q sites back inside) (o,u,s)).I)) ≤
      ((Fintype.card (carrier (sourceRows (vectorSource input req) hb) Q sites) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * (∑ o, ∑ u, ∑ s, Kc o u s) ∧
    119808 * (∑ o, ∑ u, ∑ s, Kc o u s) ≤
      (∑ o, ∑ u, ∑ s, drawStars (installedDraw (sourceRows (vectorSource input req) hb) Q sites back) o u s) +
        119808 * (∑ o, ∑ u, ∑ s, drawMids (installedDraw (sourceRows (vectorSource input req) hb) Q sites back) o u s) +
      3115008 * 2^40 * ε * ((Fintype.card (carrier (sourceRows (vectorSource input req) hb) Q sites) : ℚ) * (2^128 * 2^128)) := by
  let ev := sourceEvidence (vectorSource input req) hb Q sites back inside (fun z => (idx z).1) r release info
  have before := sourceBefore (vectorSource input req) hb Q sites back inside (fun z => (idx z).1) r release info
  have links := ranksOfVector (sourceRows (vectorSource input req) hb) Q sites back inside splitAt perm ψ sd cover r idx hb
    secret dest keyAt ev (vectorCache input req hb)
  exact inactivePopulation (sourceRows (vectorSource input req) hb) Q sites back inside splitAt perm ψ sd cover r idx hb
    messages top secret dest keyAt coins (preBasis r release)
    (fromColumns (sourceRows (vectorSource input req) hb) Q sites back (fun z => (idx z).1) hb r release before)
    ev links data ε size

#print axioms vectorPopulation
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
