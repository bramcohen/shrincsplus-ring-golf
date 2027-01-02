import ReaderInstalledCompiled2752
import ReaderLinkCarrier2752

/-! Key records at the compiled row. -/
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

structure LinkReadout.LeafRecords where
  first : ℕ → ℕ → ℕ → ℕ → Option Query
  node : ℕ → ℕ → ℕ → Option (BitVec 129)

namespace SignedRow
open LinkReadout
open _root_.Alias29.Images.Pk (pkRootOf)

variable {V J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow V) (Q : ℕ)
variable [MemberTab (Member F T a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)


variable (leaf : Member F T a D R → Half → Half → LeafRecords)

def linkRecords (u : Member F T a D R) (i j : Half) : Records where
  W := extend D ∅ (MemberTab.tab u)
  first := (leaf u i j).first
  node := (leaf u i j).node
  pair := KeygenTie.narrow (rows u).signing.pair

theorem link_key (u : Member F T a D R) (i j : Half) :
    let r := linkRecords rows leaf u i j
    packetKey (extend D ∅ (MemberTab.tab u)) (rows u).signing.pair =
      pkRootOf r.pair r.keyC := by
  intro r
  change evalWithAnswerFn r.W (root r.pair) = _
  simp only [root,repeats,evalWithAnswerFn_bind,evalWithAnswerFn_pure,evalWithAnswerFn_hQuery,
    Records.keyC,Records.keyB,Records.keyA]

theorem link_fixed (u : Member F T a D R) (i j : Half) (q : Query) :
    let r := linkRecords rows leaf u i j
    q ∈ ({merge r.pair,repeatQ 0 r.keyA,repeatQ 1 r.keyB} : Finset Query) →
      (compiled rows Q u).input.keep q ∧ (compiled rows Q u).input.fixed q := by
  intro r h
  exact ⟨.inr h,.inr h⟩

variable (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half)

theorem link_generated (hb : Bank.book ⊆ D) (top : scanAt rows Q sites back ω i j) :
    let u := indexAt rows Q sites back ω
    let r := linkRecords rows leaf u i j
    drawKey (installedDraw rows Q sites back) (ω.val,i,j) = pkRootOf r.pair r.keyC :=
  (generated rows Q sites back ω i j hb top).trans
    (link_key rows leaf (indexAt rows Q sites back ω) i j)

#print axioms link_key
#print axioms link_fixed
#print axioms link_generated
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
