import Uniform2754FinalRawTrial21
import Uniform2754FinalLayouts21
import Uniform2754FinalRedraw21
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace KeptNet
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, Fresh.Kept.Execution (p k) (fail k) (x k) e r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Reentry.Ordinary2754

open scoped BigOperators
open _root_.Alias29.U2754.Images (Packet RawTable layouts unpackCoefficients fieldCount installedTransfer install request)
set_option synthInstance.maxSize 35000



open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Bank (Context book included)
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches allCalls service)
open _root_.Alias29.Shortage (Ans)
open _root_.Uniform2754.Calls (Fair)
open External
attribute [local irreducible] _root_.Alias29.U2754.Images.Kept.paid _root_.Alias29.U2754.Images.Bank.book

variable (z : Service) (sk : SecretKey) {sz : Sizes} (alg : Programs sz)
    (player : Adversary sz) (q : ℕ) (D : Finset Query) (sub : book ⊆ D)


open _root_.Alias29.U2754.Images (layouts_card fieldCount_pos)
variable (seed : BitVec 128)
theorem layouts_nonempty : layouts.Nonempty := by
  rw [← card_pos,layouts_card]
  exact fieldCount_pos

def packetTrial : ProbComp (Bool × ℕ) :=
  Counter92.redraw unpackCoefficients layouts_nonempty (rawTrial z sk alg player D sub seed)

theorem packetTrial_mean :
    Pr[InstallGame.wins q | packetTrial z sk alg player D sub seed] =
      (livePackets z sk alg player q D sub seed).ideal := by
  rw [probEvent_eq_ev_ind,packetTrial]
  have nn (r : RawTable) : 0 ≤ rawReward z sk alg player q D sub seed r :=
    expect_nonneg fun h _ => live_nn z sk alg player q D sub _
  rw [redraw_mean unpackCoefficients layouts_nonempty _ _ _ nn (rawTrial_mean z sk alg player q D sub seed)]
  let image := livePackets z sk alg player q D sub seed
  change ENNReal.ofReal ((𝔼 u ∈ layouts, image.pay u : ℚ):ℝ) = image.ideal
  rw [expect_eq_sum_div_card,layouts_card,Installation.ideal,Rat.cast_div,Rat.cast_natCast]
#print axioms packetTrial_mean
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
