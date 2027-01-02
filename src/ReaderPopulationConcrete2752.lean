import ReaderPopulationUndo2752
import ReaderLinkConcrete2752

/-! Ordered evidence over one concrete population readout. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size programs)
open Channel Channel.Live Uniform2752.Reader.PM
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg Coins)
open _root_.Uniform2752.Reader.Prep (Tags)
open _root_.Alias29.U2754.Images
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book

open _root_.Alias29.U2752 (legacy2752)
namespace SignedRow
open _root_.Uniform2752.Reader.Prep.Measure.Snapshot (undoKeep undo_prefixMask)
open PopulationScope (domain bank sites trials messages)

variable {J Z : Type} [Fintype Z] [DecidableEq J] {F : J → Failures}
    {T : Tags J Z} (a : Adversary size) (Q : ℕ) {R : Type} [Fintype R]
    [MemberTab (Member F T a (domain a Q) R) (domain a Q)]
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : DirectData (Member F T a (domain a Q) R))
    (f : OwnerInputs (Member F T a (domain a Q) R))

variable (policy : RawTable → Coins → History size → Query → Bool)


open Physical

variable (W : DirectData (Member F T a (domain a Q) R))
    (back : LocalPool (Rows T a (domain a Q) R) (domain a Q) (Q-6) →
      Half → Half → Tables (domain a Q)) {E : Type} [Fintype E]

structure OrderedEvidence
    (u : PoolReadout (installedDraw (directRows W (bank a Q)) Q (sites a Q) back)
      a (sites a Q) E) : Prop where
  issued : IssuedEvidence (directRows W (bank a Q)) Q (sites a Q) back (trials a Q)
  agreement : DirectAgreement W (bank a Q) Q (sites a Q) back (trials a Q) u
  upper : UpperRows (directRows W (bank a Q)) Q (sites a Q) back (fun z => (u.index z).1)
    (preBasis PoolReadout.raw (fun c : PoolReadout.Basis a E =>
      policy (PoolReadout.raw c) (PoolReadout.tape c)))
  rank : RankEvidence (directRows W (bank a Q)) Q (sites a Q) back (trials a Q)
    (A := fun _ : PoolReadout.Basis a E => Tab (domain a Q)) (Aux := fun _ _ => Unit)
    PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
    (PoolReadout.cover (sites a Q)) PoolReadout.raw u.index (bank a Q) PoolReadout.secret
    (directCache W (bank a Q) Q (sites a Q) back (trials a Q) u agreement)

theorem orderedEvidence_of_eq (same : W = inverseOrdered a Q input d f policy) :
    ∀ u : PoolReadout (installedDraw (directRows W (bank a Q)) Q (sites a Q) back)
      a (sites a Q) E, OrderedEvidence a Q policy W back u := by
  subst W
  intro u
  exact ⟨inverseIssued a Q input d f policy back,
    inverseAgreement a Q input d f policy back u,
    inverseUpper a Q input d f policy back u,
    inverseRankEvidence a Q input d f policy back u⟩

#print axioms orderedEvidence_of_eq
end SignedRow
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Windows (castQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (legacy2752)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask (productFail L2752 W2752)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder (paidBase)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.KernelMatch (rowBase oldEligible)
open _root_.Uniform2752.Reader.ConcreteKernel
  (DecodedKernel liftedMemberTab2752 liftedMove2752 tagRow_of_perm obsHead_of_perm
   idle_of_perm rowCount_card_of_perm)
open _root_.Uniform2752.Reader.MenuMaskStable
  (replaceTableSlot columnLaw_of_fiber_shift liftedRoom_of_columnLaw)
open _root_.Uniform2752.Reader.SourceObservation (gridTag)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (PairGrid)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Tp)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
open scoped ENNReal Classical BigOperators
noncomputable section

namespace ConcretePopulationSpec
variable {a : Adversary _root_.Alias29.U2752.SignerLog.sub.sizes} {Q : ℕ}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}
  {sel : (forwardLeaves (domain a Q) (bank a Q)
      (paidBase (bank a Q) input)).2.2.LiveLeaf
    (fun k => usable (productFail (L2752 (domain a Q))
      (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
        (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → Draw}
  {panels : (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B →
    PhysicalTag _root_.Alias29.U2752.SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)



open Uniform2754.Compiler Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter (size)
set_option synthInstance.maxSize 35000

theorem orderedEvidence (d : DirectData S.LinkMember) (f : OwnerInputs S.LinkMember)
    (policy : RawTable → Coins → History size → Query → Bool)
    (same : letI := S.memberTab
            S.d = inverseOrdered a Q input d f policy) :
    letI := S.memberTab
    OrderedEvidence a Q policy S.d S.back S.readout := by
  letI := S.memberTab
  exact orderedEvidence_of_eq a Q input d f policy S.d S.back same S.readout

#print axioms orderedEvidence
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
