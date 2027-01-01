import Uniform2752NoncePoolCount

/-! Choose the domain and complete all columns at once. See NonceCount2752.md. -/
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


open Finset
open _root_.Alias29.U2754.Images (request unpackCoefficients install RawTable select gather read_installed)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling

namespace SignedRow
open PopulationScope
variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} {a : Adversary size} {R : Type} [Fintype R] [Nonempty R]
    {keys : ProbComp J} (Q : ℕ)
    (rows : Member F T a (domain a Q) R → SignedRow Supplier.Var)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (rules : RawTable → Coins → BaseRules)

abbrev scopedRows := poolRows rows rules (bank a Q)
abbrev scopedPlan := plan (compiled (scopedRows Q rows rules) Q) (sites a Q)

theorem completePopulation (rep : T.Represents keys)
    (room : Room (scopedRows Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows) :
    ∃ (b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q))
      (u : PoolReadout (installedDraw (scopedRows Q rows rules) Q (sites a Q) b)
        a (sites a Q) (Replicas (scopedRows Q rows rules) Q (sites a Q))),
      (∀ ω i j, scanAt (scopedRows Q rows rules) Q (sites a Q) b ω i j) →
      IssuedEvidence (scopedRows Q rows rules) Q (sites a Q) b (trials a Q) →
      PoolBounds rows rules (bank a Q) Q (sites a Q) b (trials a Q) u := by
  obtain ⟨b,⟨u⟩⟩ := poolReadout (scopedRows Q rows rules) Q (sites a Q) room
  exact ⟨b,u,fun top prior => poolPopulation rows rules (bank a Q) Q (sites a Q) b
    (trials a Q) u rep (messages a Q) top traceOK prior⟩

theorem roomOfColumn (law : ColumnLaw (scopedPlan Q rows rules)
    (coinAt T a (domain a Q) R) (originalAt T a (domain a Q) R installationSeed (sites a Q))) :
    Room (scopedRows Q rows rules) Q (sites a Q) := law.room (Q-6)

#print axioms completePopulation
#print axioms roomOfColumn
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
