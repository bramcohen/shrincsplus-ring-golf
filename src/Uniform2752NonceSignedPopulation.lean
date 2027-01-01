import Uniform2752NonceRunPopulation
import Uniform2752NonceCacheGrid
/-! See NonceRun2752.md. -/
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
variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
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

theorem signedPopulation
    (messages : ∀ r m, msg r m ∈ D)
    (top : ∀ ω i j, scanAt rows Q sites back ω i j)
    (secret : C → SecretKey)
    (dest : ∀ y, destination splitAt perm ψ sd cover r idx y = lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (idx y).1 = key y.2.1 y.2.2)
    (coins : ∀ y z, (idx y).1 = (idx z).1 →
      (installedDraw rows Q sites back).coins y.1 = (installedDraw rows Q sites back).coins z.1)
    (locality : CacheLocal rows Q sites back inside (fun z => (idx z).1))
    (data : IssuedEvidence rows Q sites back inside)
    (ε : ℚ) (size : (Fintype.card {o // ¬ (installedDraw rows Q sites back).usable o} : ℚ) = ε * Fintype.card (carrier rows Q sites))
    (bad : (carrier rows Q sites) × Half × Half → Prop)
    (rep : ∀ p, C × Zeros p × Tab D → (Nonces p → BitVec 256) → Prop)
    (activity : ∀ p z, clearIssue (runTrial rows Q sites back inside) p z →
      rep p (projection splitAt perm ψ sd cover r idx hb (compute secret) p z)
        (tuple splitAt perm ψ sd cover r idx hb (compute secret) p z))
    (rare : (∑ z, ind (bad z)) ≤ (Fintype.card ((carrier rows Q sites) × Half × Half) : ℚ) / 2^1500)
    (goodMap : ∀ p z, ¬ bad z →
      (∑ x, ind (rep p (projection splitAt perm ψ sd cover r idx hb (compute secret) p z) x)) ≤
        Fintype.card (Nonces p → BitVec 256) * (119808 * Short2755.Windows.floorQ : ℚ)) :
    let π := projection splitAt perm ψ sd cover r idx hb (compute secret)
    let Kc := places π (marked π (clearIssue (runTrial rows Q sites back inside)))
    (∑ o, ∑ u, ∑ s, ind (((runTrial rows Q sites back inside) (o,u,s)).I)) ≤
      ((Fintype.card (carrier rows Q sites) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * (∑ o, ∑ u, ∑ s, Kc o u s) ∧
    119808 * (∑ o, ∑ u, ∑ s, Kc o u s) ≤
      (∑ o, ∑ u, ∑ s, drawStars (installedDraw rows Q sites back) o u s) +
        119808 * (∑ o, ∑ u, ∑ s, drawMids (installedDraw rows Q sites back) o u s) +
      3115008 * 2^40 * ε * ((Fintype.card (carrier rows Q sites) : ℚ) * (2^128 * 2^128)) := by
  exact runPopulation (installedDraw rows Q sites back) splitAt perm ψ sd cover r idx hb
    (compute secret) (runTrial rows Q sites back inside)
    (cacheGrid rows Q sites back inside (fun z => (idx z).1) hb messages top
      (destination splitAt perm ψ sd cover r idx) secret dest keyAt coins locality data)
    ε size bad rep activity rare goodMap

#print axioms signedPopulation
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
