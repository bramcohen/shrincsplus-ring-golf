import Uniform2752NonceTopStep
import Uniform2752NoncePoolComplete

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

section
open _root_.Alias29.Images.Pk (root merge repeatQ repeats)
open _root_.Alias29.U2754.Images
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace SignedRow
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] {D : Finset Query}
    (rows : Member F T a D R → SignedRow Supplier.Var)
    (rules : RawTable → Coins → BaseRules)
    (hb : Bank.book ⊆ D) (Q : ℕ)
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows T a D R) D (Q-6) → Half → Half → Tables D)
variable [MemberTab (Member F T a D R) D]

abbrev scanRows := poolRows (scanInput rows) rules hb

theorem scanOptional (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w})
    (i j : Half) :
    evalWithAnswerFn (extend D ∅ ((installedDraw (scanRows rows rules hb) Q sites back).lastTable
      ω.val i j)) (Top.root Top.scanFull (key i j)) =
      memberScan (indexAt (scanRows rows rules hb) Q sites back ω) := by
  let rs := scanRows rows rules hb
  let t := indexAt rs Q sites back ω
  let B := installedDraw rs Q sites back
  have a : Attached (compiled rs Q t).menu (rs t).seed (ordinaryHash t)
      (key i j) (B.gate ω i j) :=
    attachedExpanded (prepare (compiled rs Q)) sites (Q-6) back ω i j
  exact TopReplay.optional a (lastKeeps B ω i j) hb
    (installedCoeff rs Q sites back ω i j) rfl
    (fun _ mem => ⟨.inl (.inr mem),.inl (.inr mem)⟩)

theorem scanOfMembers
    (ω : {w // (installedDraw (scanRows rows rules hb) Q sites back).usable w}) (i j : Half) :
    scanAt (scanRows rows rules hb) Q sites back ω i j := by
  exact congrArg (fun x : Option (Node × Node) => x.getD (0,0))
    (scanOptional rows rules hb Q sites back ω i j)

#print axioms scanOptional
#print axioms scanOfMembers
end SignedRow

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (rules : RawTable → Coins → BaseRules)


abbrev scanned := scopedRows Q (scanInput rows) rules

theorem scannedPopulation (rep : T.Represents keys)
    (room : Room (scanned Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (scanned Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (scanned Q rows rules) Q (sites a Q))),
      IssuedEvidence (scanned Q rows rules) Q (sites a Q) b (trials a Q) →
      PoolBounds (scanInput rows) rules (bank a Q) Q (sites a Q) b (trials a Q) u := by
  obtain ⟨b,u,give⟩ := completePopulation Q (scanInput rows) rules rep room traceOK
  exact ⟨b,u,give (scanOfMembers rows rules (bank a Q) Q (sites a Q) b)⟩

#print axioms scannedPopulation
end SignedRow
end

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
