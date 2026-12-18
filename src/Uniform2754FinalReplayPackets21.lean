import Uniform2754FinalInstalled21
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


private theorem castMean {A : Type} [Fintype A] (f : A → ℚ) :
    (𝔼 r, (f r : ℝ)) = ((𝔼 r, f r : ℚ):ℝ) := by
  simp only [expect_eq_sum_div_card,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast]

private theorem conditionalTotal {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (v : A → ℚ) (b : B) :
    (∑ r with f r = b, v r) =
      ((univ.filter fun r => f r = b).card:ℚ) * (𝔼 r ∈ univ.filter (fun r => f r = b), v r) := by
  let S := univ.filter fun r => f r = b
  change (∑ r ∈ S, v r) = (S.card:ℚ) * (𝔼 r ∈ S, v r)
  rw [expect_eq_sum_div_card]
  by_cases h : S = ∅
  · simp [h]
  · exact (mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr h)).ne' : (S.card:ℚ) ≠ 0)).symm

def replayInstallation (seed : BitVec 128) (domain : Finset Query)
    (cover : ∀ i, request seed i ∈ domain)
    (reward : (↥domain → BitVec 256) → ℚ) (nn : ∀ h, 0 ≤ reward h) : Installation where
  seed := seed
  domain := domain
  cover := cover
  reward h := (reward h : ℝ)
  run r := 𝔼 z, reward (install seed domain cover r z)
  pay u := 𝔼 r ∈ univ.filter (fun r : RawTable => unpackCoefficients r = u),
    𝔼 z, reward (install seed domain cover r z)
  nn _ _ := expect_nonneg fun _ _ => expect_nonneg fun _ _ => nn _
  perRaw r := (castMean (fun z => reward (install seed domain cover r z))).le
  cost u _ := (conditionalTotal unpackCoefficients
    (fun r => 𝔼 z, reward (install seed domain cover r z)) u).le

#print axioms replayInstallation
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
