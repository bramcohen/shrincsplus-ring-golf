import Uniform2754FinalReplayPackets21
import Uniform2754FinalAllCalls21
import Uniform2754FinalGame21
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

def restriction {D : Finset Query} (sub : book ⊆ D) : ↥book ↪ ↥D :=
  ⟨fun i => ⟨i.val,sub i.property⟩,fun _ _ h => Subtype.ext (congrArg (fun j : ↥D => j.val) h)⟩

variable (z : Service) (sk : SecretKey)
def excluded (c : Context) := ∃ m, _root_.Alias29.Cycles.cutoff < _root_.Alias29.U2754.Images.Kept.paid (service z) sk m c

theorem excludedMean {D : Finset Query} (sub : book ⊆ D) (okRun : LocalMatches z sk) :
    (𝔼 h : ↥D → BitVec 256, if excluded z sk (h ∘ restriction sub) then (1:ℝ) else 0) ≤ 1/2^132 := by
  have law := Fair.restrict (V:=BitVec 256) (restriction sub)
  let f := fun c : Context => if ∃ m, _root_.Alias29.Cycles.cutoff < _root_.Alias29.U2754.Images.Kept.paid (service z) sk m c then (1:ℝ) else 0
  apply le_trans _ ((law f).le.trans (allCalls z sk okRun))
  apply expect_le_expect
  intro h _
  unfold f excluded
  split <;> exact le_rfl

variable {sz : Sizes} (alg : Programs sz) (player : Adversary sz) (q : ℕ) (D : Finset Query) (sub : book ⊆ D)
def liveValue (h : ↥D → BitVec 256) : ℚ :=
  if excluded z sk (h ∘ restriction sub) then 0 else
    InstallGame.withKey alg player q sk (extend D ∅ h)

def livePackets (seed : BitVec 128) : Installation :=
  replayInstallation seed D (fun _ => sub (included rfl)) (liveValue z sk alg player q D sub)
    (by intro h; unfold liveValue; split; exact le_rfl; exact (chance_ok _ _).1)

theorem liveBound (seed : BitVec 128) (okRun : LocalMatches z sk) :
    ENNReal.ofReal (umean (↥D → Ans) (fun x => InstallGame.withKey alg player q sk (extend D ∅ x)):ℝ) ≤
      ENNReal.ofReal ((1/2^132:ℚ):ℝ) + (livePackets z sk alg player q D sub seed).value := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  change _ ≤ ((1/2^132:ℚ):ℝ) + 𝔼 h, (liveValue z sk alg player q D sub h : ℝ)
  have loss := excludedMean z sk sub okRun
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  apply le_trans _ (add_le_add loss le_rfl)
  rw [←expect_add_distrib]
  unfold umean
  rw [Rat.cast_div,Rat.cast_sum,Rat.cast_natCast, ←card_univ, ←expect_eq_sum_div_card]
  apply expect_le_expect
  intro h _
  unfold liveValue
  split
  · simp only [Rat.cast_zero,add_zero]
    exact_mod_cast (chance_ok _ _).2.1
  · simp
theorem experimentBound (seed : SecretKey → BitVec 128)
    (okRun : ∀ k, LocalMatches z k) (cover : InstallGame.domain alg player ⊆ D) :
    Pr[InstallGame.wins q | experiment alg player] ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) +
      ENNReal.ofReal (biasFactor:ℝ) * expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
        (fun k => (livePackets z k alg player q D sub (seed k)).ideal) := by
  rw [InstallGame.eager alg player q D cover]
  let image := fun k => livePackets z k alg player q D sub (seed k)
  refine le_trans ?_ (add_le_add le_rfl (installationMean ($ᵗ SecretKey : ProbComp SecretKey) image))
  have h := expectedValue_mono ($ᵗ SecretKey : ProbComp SecretKey)
    (fun k => liveBound z k alg player q D sub (seed k) (okRun k))
  rw [expectedValue_add,expectedValue_const (by simp)] at h
  exact h

#print axioms liveBound
#print axioms experimentBound
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
