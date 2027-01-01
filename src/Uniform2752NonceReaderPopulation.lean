import Uniform2752NonceReturnSupplier
import Uniform2752NonceReaderInputs
/-! Population bounds with the physical keygen fallback. See NonceCount2752.md. -/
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
    (rules : RawTable → Coins → BaseRules)
variable [MemberTab (Member F T a (domain a Q) R) (domain a Q)]



def SupplierEvidence : Prop :=
  ∀ t, let s := returnSource rows rules (bank a Q) Q t
       s.ShotTransfer (domain a Q) ∧ s.HeadAgreement (domain a Q)

theorem readerPopulation (rep : T.Represents keys)
    (room : Room (selectedRows Q rows rules) Q (sites a Q)) (traceOK : TraceReady rows)
    (ok : SupplierEvidence Q rows rules) :
    ∃ b : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) → Half → Half → Tables (domain a Q),
      let B := installedDraw (selectedRows Q rows rules) Q (sites a Q) b
      let tr := runTrial (selectedRows Q rows rules) Q (sites a Q) b (trials a Q)
      Nonempty (PoolReadout B a (sites a Q) (Replicas (selectedRows Q rows rules) Q (sites a Q))) ∧
      ReaderAllowance.Inputs B.usable (drawStars B) (drawMids B) (fun o i j => (tr (o,i,j)).I) := by
  have agree : ReturnAgreement rows rules (bank a Q) Q :=
    fun t => ReturnChoice.Source.returnsOfShots (ok t).1 (ok t).2
  obtain ⟨b,u,hi,hk⟩ := selectedPopulation Q rows rules rep room traceOK agree
  let rs := selectedRows Q rows rules
  let B := installedDraw rs Q (sites a Q) b
  exact ⟨b,⟨u⟩,ReaderAllowance.inputs B.usable (drawStars B) (drawMids B)
    (fun o i j => (runTrial rs Q (sites a Q) b (trials a Q) (o,i,j)).I)
    (unusableMass rs Q (sites a Q) b rep) hi hk⟩

#print axioms readerPopulation
end SignedRow

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
