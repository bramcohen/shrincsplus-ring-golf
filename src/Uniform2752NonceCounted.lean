import Uniform2752NonceSignedPopulation
import Uniform2752NonceExtract
import Uniform2752NonceNoIssue

/-! Physical nonce comparisons. See NonceCount2752.md. -/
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
open Physical
variable {L W : Type} [Fintype (carrier rows Q sites)] [Fintype C] [Fintype L] [Fintype W]
    {A : C → Type} [∀ b, Fintype (A b)] [∀ b, Nonempty (A b)]
    {Aux : C → L → Type} [∀ b k, Fintype (Aux b k)]
    (splitAt : ∀ b k, W ≃ A b × Aux b k) (perm : ∀ b, L → Equiv.Perm (A b))
    (ψ : ∀ b, Tab D ≃ L × A b)
    (sd : C → BitVec 128) (cover : ∀ b l, request (sd b) l ∈ D) (r : C → RawTable)
    (idx : ((carrier rows Q sites) × Half × Half) ≃ C × L × W) (hb : Bank.book ⊆ D)


def RankEvidence (secret : C → SecretKey)
    (ev : CacheEvidence rows Q sites back inside (fun z => (idx z).1)) : Prop :=
  ∀ (z : carrier rows Q sites × Half × Half) (u : (installedDraw rows Q sites back).usable z.1)
    (p : P) (j : ℕ), (runTrial rows Q sites back inside z).AtPlace j p →
    let t := indexAt rows Q sites back ⟨z.1,u⟩
    let g := Count.Grid.physical splitAt perm ψ sd cover r idx hb
    (ev.cache t).success p ∧ Count.Extracts (ev.cache t) p (Count.labels p (g.word z)
      (tuple splitAt perm ψ sd cover r idx hb (compute secret) p z))

theorem countedPopulation
    (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (secret : C → SecretKey)
    (dest : ∀ y, destination splitAt perm ψ sd cover r idx y = lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (idx y).1 = key y.2.1 y.2.2)
    (coins : ∀ y z, (idx y).1 = (idx z).1 →
      (installedDraw rows Q sites back).coins y.1 = (installedDraw rows Q sites back).coins z.1)
    (basis : UpperBasis C)
    (origin : UpperRows rows Q sites back (fun z => (idx z).1) basis)
    (ev : CacheEvidence rows Q sites back inside (fun z => (idx z).1))
    (links : RankEvidence rows Q sites back inside splitAt perm ψ sd cover r idx hb secret ev)
    (data : IssuedEvidence rows Q sites back inside)
    (ε : ℚ) (size : (Fintype.card {o // ¬ (installedDraw rows Q sites back).usable o} : ℚ) = ε * Fintype.card (carrier rows Q sites)) :
    let π := projection splitAt perm ψ sd cover r idx hb (compute secret)
    let Kc := places π (marked π (clearIssue (runTrial rows Q sites back inside)))
    (∑ o, ∑ u, ∑ s, ind (((runTrial rows Q sites back inside) (o,u,s)).I)) ≤
      ((Fintype.card (carrier rows Q sites) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * (∑ o, ∑ u, ∑ s, Kc o u s) ∧
    119808 * (∑ o, ∑ u, ∑ s, Kc o u s) ≤
      (∑ o, ∑ u, ∑ s, drawStars (installedDraw rows Q sites back) o u s) +
        119808 * (∑ o, ∑ u, ∑ s, drawMids (installedDraw rows Q sites back) o u s) +
      3115008 * 2^40 * ε * ((Fintype.card (carrier rows Q sites) : ℚ) * (2^128 * 2^128)) := by
  let g := Count.Grid.physical splitAt perm ψ sd cover r idx hb
  let c := Count.physicalBook g
  have locality := cacheOfSupplier rows Q sites back inside (fun z => (idx z).1)
    basis hb origin ev
  refine signedPopulation rows Q sites back inside splitAt perm ψ sd cover r idx hb
    messages top secret dest keyAt coins locality data ε size (Count.bad c) g.rep ?_
    (Count.catalogRare c) (fun p z ok => g.countAt p (deepAtPlace p (compute secret p)) z ok)
  rintro p z ⟨clear,j,first⟩
  have u : (installedDraw rows Q sites back).usable z.1 := by
    by_contra off
    exact clear.2.2 ⟨j,first.1,trialOff a Q (installedDraw rows Q sites back) inside
      (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back) z off j⟩
  have link := links z u p j first.2.2.2.2.2.2.2
  let v := tuple splitAt perm ψ sd cover r idx hb (compute secret) p z
  change g.rep p (g.keep p (deepAtPlace p (compute secret p)) z) v
  rw [g.atKeep]
  apply Count.fromCache _ _ _ link.1 link.2
  have inactive := unkept (runTrial rows Q sites back inside z) first
  have keep := trialKept a Q (installedDraw rows Q sites back) inside
    (drawKey (installedDraw rows Q sites back)) (retained rows Q sites back) z u
  change (runTrial rows Q sites back inside z).kept = _ at keep
  rw [keep] at inactive
  change ¬ (cacheMenu rows Q sites back z u).active p at inactive
  rw [(ev.supplied z u).active] at inactive
  exact inactive

#print axioms countedPopulation
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
