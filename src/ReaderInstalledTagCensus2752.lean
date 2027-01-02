import ReaderFullPayment2752
import ReaderTagCensus2752

/-! Discharge the tag premise on the installed grid by its two exact counts. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 250000
set_option exponentiation.threshold 10000

namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
open Finset ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge (castQ)
open Short2755.Windows (floorQ biasFactor)
open Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Short2755.Primary.RootGame.FitsCert (Tail Branch P)
open Short2755.Primary.RootGame.Alias29.External (config)
open Short2755.Primary.RootGame.Alias29.External.Stopped (signal)
open _root_.Alias29.TableRun (erun)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts DigTab tab)
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open _root_.Alias29.U2754.Images (RawTable Bank)
open _root_.Alias29.U2754.DigestP (Carry)
open _root_.Alias29.U2752 (images2752 SignerLog legacy2752)
open _root_.Alias29.Contest (machinePrograms)
open _root_.Uniform2752.Reader.Prep (Draw Tags)
open _root_.Uniform2752.Reuse.Mask
  (avgKeys nu productFail layoutDeep upperHiTop upperHiSuffix upperHiBranch UpperRow OwnerRow
   L2752 W2752)
open Uniform2754.Compiler.Tape.ReaderService (Desk Bid)
open _root_.Uniform2752.Reuse.Mask.LogRows (Ut₀ Us₀ Ub₀ Uo₀)
open _root_.Uniform2752.Reader.PaidCylinder
  (paidBase paidBase_ft paidBase_fs paidBase_fb paidBase_fo)
open _root_.Uniform2752.Reader.ForwardLeaves (forwardLeaves tagInputs2752)
open _root_.Uniform2752.Reader.SourceObservation
  (gridTag gridObs observation_count_le suffix_bill)
open _root_.Uniform2752.Reader.ConcretePopulation (ConcretePopulationSpec)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (emptyCore)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Channel (states)
open Uniform2754.Compiler (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
  (Tp ind GridData gridServiceP gridDestP gridIEP key Run IsSign
   IGen ILaunch StepsOff HitDQ HitMid HitUp J readerGamma readerGamma')
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
  (Supplier)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.SignedRow
  (runTrial IssuedEvidence directScan)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.PopulationScope
  (domain bank extra sites trials messages)
open scoped ENNReal Classical BigOperators
noncomputable section

namespace Reprice

variable
    {a : ShrincsGolf.Adversary SignerLog.sub.sizes} {Q : ℕ}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {sel : (forwardLeaves (domain a Q) (bank a Q)
        (paidBase (bank a Q) input)).2.2.LiveLeaf
      (fun k => usable (productFail (L2752 (domain a Q))
        (W2752 (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
          (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input))) k)) → _root_.Uniform2752.Reader.Prep.Draw}
    {proj : TagLeafProjection (tagInputs2752 (domain a Q)
      (fun _ _ => Ut₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Us₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Ub₀ (bank a Q) (paidBase (bank a Q) input))
      (fun _ _ => Uo₀ (bank a Q) (paidBase (bank a Q) input)) (bank a Q)
      (paidBase (bank a Q) input) sel).T.B}
    (S : ConcretePopulationSpec a Q input sel (proj.panels (domain a Q) _))

open _root_.Uniform2752.Reader.SourceObservation (observation_count)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const)

theorem absent_iff (i : ReaderCharge.PairGrid (S.P.space (Q - 6))) :
    tagAt S i = none ↔ ¬ S.B.usable i.1 := by
  letI : Nonempty (Fin S.dk.N) := S.neFin
  letI : Nonempty (S.P.space (Q - 6)) := S.neSpace
  let tg := ConcretePopulationSpec.tg a Q input sel
  let F := ConcretePopulationSpec.F a Q input
  let z := fun b => slots tg.T a Q (proj.panels (domain a Q) tg.T) b
  let law := fun b => ReaderCharge.atomLaw (Q - 2)
    (ReaderCharge.gameAt F tg.T Q (z b) tg.hu b)
    (ReaderCharge.optionsAt F tg.T Q (z b) b)
  refine ReaderCharge.tag_presence (fun j : ReaderCharge.PairGrid (S.P.space (Q - 6)) =>
    S.B.usable j.1) (tagAt S) (obs S) tg.T.w (ReaderCharge.lostMass F tg.T)
    (fun b y => Pr[= y | law b]) tg.T.w_nn
    (ReaderCharge.tag_total F tg.T tg.rep_tags tg.hu tg.full) ?_ ?_
    (ReaderCharge.replicate_loss S.B.usable _ S.count) S.idle_of_unusable i
  · intro b
    simpa only [expectedValue_def, tsum_fintype, mul_one] using ev_const (law b) 1
  · intro b y
    have e := observation_count F tg.T a (domain a Q) Q (Fin S.dk.N) S.P
      (z b) tg.hu S.tagRow S.obsHead (S.rowCount b) S.hRows b y
    simp only [ReaderCharge.PairGrid, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact e

/-- Fixed-desk normalization needs no fresh-tag premise. -/
theorem canonical_iff :
    Nonempty (RemainingReaderHypotheses a Q input sel proj S) ↔
    ∃ L : BeforeBids a Q input sel proj S,
      L.fee = fullPayment S ∧ L.η = fullEvent S :=
  fixed_iff S (fun i => (absent_iff S i).mp)

#print axioms absent_iff
#print axioms canonical_iff
end Reprice
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log
