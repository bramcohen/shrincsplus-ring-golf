import Uniform2752NonceWinnerSpec
import Uniform2752NonceWinnerBasis

/-! NonceWinnerBasis2752. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Uniform2752.Reader.ConcretePopulation
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Stopped (config)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab Salt tab)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2752 (SignerLog legacy2752)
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
variable {a : Adversary SignerLog.sub.sizes} {Q : ℕ}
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
    PhysicalTag SignerLog.sub.sizes Empty}
  (S : ConcretePopulationSpec a Q input sel panels)

attribute [local irreducible] Bank.book

variable
    (f : OwnerInputs (Member (F a Q input) (tg a Q input sel).T a (domain a Q)
      (Tp (min 4 (Q - 2)) × Fin S.dk.N)))
    (ordered : letI := S.memberTab; orderedData S.d (offerInputs input f) = S.d)


theorem winnerSpecEvidence :
    let V := S.winnerSpec f ordered
    letI := V.memberTab
    IssuedEvidence V.rows Q (sites a Q) V.back (trials a Q) ∧
      DirectAgreement V.d (bank a Q) Q (sites a Q) V.back (trials a Q) V.readout := by
  intro V inst
  letI := S.memberTab
  exact ⟨issuedEvidence_winner input S.d f (bank a Q) Q (sites a Q)
           V.back (trials a Q) (messages a Q),
         winnerAgreement input S.d f (bank a Q) Q (sites a Q)
           V.back (trials a Q) V.readout (messages a Q)⟩

theorem winnerSpecRanks :
    let V := S.winnerSpec f ordered
    letI := V.memberTab
    RankEvidence V.rows Q (sites a Q) V.back (trials a Q)
      (A := fun _ : PoolReadout.Basis a (Replicas V.rows Q (sites a Q)) => Tables (domain a Q))
      (Aux := fun _ _ => Unit)
      PoolReadout.split PoolReadout.identity PoolReadout.shuffle PoolReadout.seed
      (PoolReadout.cover (sites a Q)) PoolReadout.raw V.readout.index (bank a Q)
      PoolReadout.secret
      (directCache V.d (bank a Q) Q (sites a Q) V.back (trials a Q)
        V.readout (S.winnerSpecEvidence f ordered).2) := by
  intro V inst
  letI := S.memberTab
  exact winnerRankEvidence input S.d f (bank a Q) Q (sites a Q)
    V.back (trials a Q) V.readout (messages a Q)

theorem winnerSpecDraw :
    let V := S.winnerSpec f ordered
    letI := V.memberTab
    ReleaseOnBase V.d (bank a Q) Q (sites a Q) V.back V.readout →
      AtDraw V.rows Q (sites a Q) V.back (trials a Q) := by
  intro V inst rel
  letI := S.memberTab
  letI : Nonempty (Fin S.dk.N) := S.neFin
  obtain ⟨k,upper⟩ := (upperRows_iff_release V.d (bank a Q) Q (sites a Q)
    V.back V.readout).mpr rel
  exact winnerAtDraw input S.d f (bank a Q) Q (sites a Q) V.back (trials a Q)
    (tg a Q input sel).rep_tags (messages a Q) V.readout k
    (S.winnerSpecEvidence f ordered).2 upper

#print axioms winnerSpecEvidence
#print axioms winnerSpecRanks
#print axioms winnerSpecDraw
end ConcretePopulationSpec
end
end Uniform2752.Reader.ConcretePopulation
