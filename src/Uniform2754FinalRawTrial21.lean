import Uniform2754FinalEager21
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

def liveTrial (h : ↥D → BitVec 256) : ProbComp (Bool × ℕ) :=
  if excluded z sk (h ∘ restriction sub) then pure (false,0)
  else runFixed (extend D ∅ h) (InstallGame.after alg player sk) 0

theorem liveTrial_mean (h : ↥D → BitVec 256) :
    expectedValue (liveTrial z sk alg player D sub h) (fun x => ind (InstallGame.wins q x)) =
    ENNReal.ofReal (liveValue z sk alg player q D sub h : ℝ) := by
  unfold liveTrial liveValue
  split
  · rw [expectedValue_pure,ind_of_not (by simp [InstallGame.wins])]
    simp
  · exact (chance_ok _ _).2.2.symm

variable (seed : BitVec 128)
def rawTrial (r : RawTable) : ProbComp (Bool × ℕ) :=
  tableDraw D >>= fun h => liveTrial z sk alg player D sub
    (install seed D (fun _ => sub (included rfl)) r h)

def rawReward (r : RawTable) : ℚ :=
  𝔼 h, liveValue z sk alg player q D sub (install seed D (fun _ => sub (included rfl)) r h)

theorem live_nn (h : ↥D → BitVec 256) : 0 ≤ liveValue z sk alg player q D sub h := by
  unfold liveValue
  split
  · exact le_rfl
  · exact (chance_ok _ _).1

theorem rawTrial_mean (r : RawTable) :
    expectedValue (rawTrial z sk alg player D sub seed r) (fun x => ind (InstallGame.wins q x)) =
    ENNReal.ofReal (rawReward z sk alg player q D sub seed r : ℝ) := by
  let v := fun h => liveValue z sk alg player q D sub (install seed D (fun _ => sub (included rfl)) r h)
  rw [rawTrial,expectedValue_bind]
  refine Eq.trans (b:=expectedValue (tableDraw D) (fun h => ENNReal.ofReal (v h:ℝ))) ?_ ?_
  · exact congrArg (expectedValue _) (funext fun h => liveTrial_mean z sk alg player q D sub _)
  rw [Experiment.tableMean D v (fun _ => live_nn _ _ _ _ _ _ _ _)]
  unfold rawReward umean
  rw [expect_eq_sum_div_card,card_univ]
#print axioms rawTrial_mean
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
