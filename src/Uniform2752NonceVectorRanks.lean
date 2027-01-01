import Uniform2752NonceInactiveCount
import Uniform2752NonceVectorView
/-! See NonceCount2752.md. -/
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




def ordinaryVector (t : Member F T a D R) : Count.Vectors :=
  let h := extend D ∅ (MemberTab.tab t)
  fun p => Count.vectorAt p (ordinaryZeros (rows t).seed h p) h

def VectorCache (c : Member F T a D R → Supplier.Cache) : Prop :=
  ∀ t, Count.Vectors.Uses (ordinaryVector rows t) (c t) ∧
    ∀ p, ¬ (rows t).menu.active p → RecordsLeaf (rows t).menu p

theorem ranksOfOffer (secret : C → SecretKey)
    (dest : ∀ y, destination splitAt perm ψ sd cover r idx y =
      lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (idx y).1 = key y.2.1 y.2.2)
    (ev : CacheEvidence rows Q sites back inside (fun z => (idx z).1))
    (record : ∀ t p, ¬ (rows t).menu.active p → RecordsLeaf (rows t).menu p)
    (get : ∀ (z : carrier rows Q sites × Half × Half)
      (u : (installedDraw rows Q sites back).usable z.1) (p : P),
      let t := indexAt rows Q sites back ⟨z.1,u⟩
      let w := runTrial rows Q sites back inside z
      ¬ (rows t).menu.active p → Offered w.sk w.h p →
      Count.vectorAt p (Count.physicalZeros w.sk w.h p) w.h = ordinaryVector rows t p →
      (ev.cache t).success p ∧ Count.Extracts (ev.cache t) p (ordinaryVector rows t p)) :
    InactiveRanks rows Q sites back inside splitAt perm ψ sd cover r idx hb secret ev := by
  intro z u p j atP off
  let B := installedDraw rows Q sites back
  let ω : {o // B.usable o} := ⟨z.1,u⟩
  let t := indexAt rows Q sites back ω
  let w := runTrial rows Q sites back inside z
  let G := B.gate ω z.2.1 z.2.2
  let g := Count.Grid.physical splitAt perm ψ sd cover r idx hb
  let v := tuple splitAt perm ψ sd cover r idx hb (compute secret) p z
  have hash : w.h = extend D ∅ (g.dest z) := by
    change extend D ∅ (lastTableAt B z) = extend D ∅ (destination splitAt perm ψ sd cover r idx z)
    rw [dest]
  have table (a : Uniform2754.Calls.Wire.Ring) : w.h (ringQuery a) = g.word z a := by
    rw [hash]
    simp only [extend,dif_pos (g.inside a)]
    rfl
  have attach : Attached (compiled rows Q t).menu (rows t).seed (extend D ∅ (MemberTab.tab t))
      (key z.2.1 z.2.2) G :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω z.2.1 z.2.2
  have eq := zeros attach (lastKeeps B ω z.2.1 z.2.2)
    (fun c => hb (Bank.included (show (deepQuery c).1 = 0 from rfl)))
    (g.dest z) hash secret (idx z).1 (keyAt z) p
  have actual (a : Nonces p) : v a = g.word z (packets p (siteZeros G locator p) a) := by
    have e := (actualCells hb p (compute secret p) (idx z).1 (g.dest z)).2
    rw [eq] at e
    exact congrFun e a
  have keep : Keeps G D w.h := lastKeeps B ω z.2.1 z.2.2
  have off' : ¬ (compiled rows Q t).menu.active p := off
  have replay : Count.vectorAt p (Count.physicalZeros w.sk w.h p) w.h = ordinaryVector rows t p :=
    inactiveVector attach keep hb off' (record t p off)
  obtain ⟨yes,ext⟩ := get z u p off (atPlaceOffer w rfl rfl atP) replay
  have zEq : Count.physicalZeros w.sk w.h p = siteZeros G locator p := actualZeros attach keep hb p
  have arg : (fun i => w.h (ringQuery (packets p (siteZeros G locator p) i))) = v :=
    funext (fun i => (table _).trans (actual i).symm)
  have words : (fun a => w.h (ringQuery a)) = g.word z := funext table
  rw [← replay,Count.vectorAt,zEq,arg,words] at ext
  exact ⟨yes,ext⟩

#print axioms ranksOfOffer

theorem ranksOfVector (secret : C → SecretKey)
    (dest : ∀ y, destination splitAt perm ψ sd cover r idx y =
      lastTableAt (installedDraw rows Q sites back) y)
    (keyAt : ∀ y, secret (idx y).1 = key y.2.1 y.2.2)
    (ev : CacheEvidence rows Q sites back inside (fun z => (idx z).1))
    (cache : VectorCache rows ev.cache) :
    InactiveRanks rows Q sites back inside splitAt perm ψ sd cover r idx hb secret ev := by
  refine ranksOfOffer rows Q sites back inside splitAt perm ψ sd cover r idx hb secret dest
    keyAt ev (fun t => (cache t).2) ?_
  intro z u p t w _ out replay
  have use := (cache t).1
  have yes := Count.Vectors.atOffer (ordinaryVector rows t) p out replay
  exact ⟨(use.1 p).mpr yes,Count.Vectors.extract (ordinaryVector rows t) p use yes⟩

#print axioms ranksOfVector
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
