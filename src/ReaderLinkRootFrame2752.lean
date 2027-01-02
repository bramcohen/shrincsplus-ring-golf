import ReaderLinkCompiled2752
import ReaderLinkWitness2752
import ReaderLinkSelected2752

/-! Key targets on the refined setup frame. -/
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


open LinkReadout LinkReadout.Exposure

def LinkReadout.Records.info (r : Records) : KeyInfo := (r.pair,r.keyA,r.keyB)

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

variable (ω : {o // (installedDraw rows Q sites back).usable o}) (i j : Half)


theorem link_info (hb : Bank.book ⊆ D) (top : scanAt rows Q sites back ω i j) :
    let u := indexAt rows Q sites back ω
    let B := installedDraw rows Q sites back
    evalWithAnswerFn (extend D ∅ (B.lastTable ω.val i j)) (enriched (key i j)) =
      (linkRecords rows leaf u i j).info := by
  let u := indexAt rows Q sites back ω
  let h := extend D ∅ (MemberTab.tab u)
  let B := installedDraw rows Q sites back
  let H := extend D ∅ (B.lastTable ω.val i j)
  let p := (rows u).signing.pair
  let r := KeygenTie.narrow p
  have att : Attached (prepare (compiled rows Q) u).menu (rows u).seed h
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rows Q)) sites (Q-6) back ω i j
  have eq : ∀ q ∈ rootCells h p, H q = h q :=
    rootRead att (lastKeeps B ω i j) hb p (fun _ m => ⟨.inr m,.inr m⟩)
  have one := eq (merge r) (by simp [rootCells,r])
  have two := eq (repeatQ 0 (h (merge r))) (by simp [rootCells,r])
  change evalWithAnswerFn H (enriched (key i j)) = (linkRecords rows leaf u i j).info
  rw [diagnose_eval]
  change (evalWithAnswerFn H (Top.root Top.scanFull (key i j))).getD (0,0) = p at top
  rw [top]
  change (r,H (merge r),H (repeatQ 0 (H (merge r)))) = _
  rw [one,two]
  rfl

#print axioms link_info
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
