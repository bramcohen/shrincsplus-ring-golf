import Uniform2754FinalGlobal21

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-line supply of the key law and of `top` from the 2,754 top (Uniform2754FinalGlobal21 `fundedGlobal21`, 96-128; FixedGlobal21 78-86), as two restatements of landed lemmas:
(1) `law_of_seeds (prior : 𝒮[keys >>= lower] = 𝒮[original D]) (fail) (g) (matchKeys : forall k, forall t in support (lower k), fail k = g t) (trees : Forest g) : Laws keys fail`
is `Alias29.Shortage.Keys.laws prior fail g matchKeys trees` (Alias29ColumnKeyLaws 40; the 2,754 top passes it to `mixed_horizon`; `Laws` and `Forest` do not mention the scan point, so the P-line `law` is the same object). With `keys := original (runDomain z opponent)`, `lower := fun k => pure k`,
`g := fail := fixedFailures z opponent`, `trees := fixedForest z opponent` (FixedGlobal21 78-86) the hypotheses `prior`, `matchKeys` are closed there.
(2) `top_of_experiment (okRun : forall k, LocalMatches z k) (ideal : expectedValue ($ᵗ SecretKey) (fun k => (runPackets Q z opponent k).ideal) <= expectedValue keys amount) :
Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] <= ENNReal.ofReal (1/2^132) + ENNReal.ofReal biasFactor * expectedValue keys amount`
is the last three lines of `fundedGlobal21` (`experimentBound z (candidateRun z) opponent Q (runDomain z opponent) subset_union_left seed128 okRun subset_union_right`, then `ideal` in the expectation), i.e. the P-line `top` with `actual := Pr[InstallGame.wins Q | experiment (candidateRun z) opponent]`.
Adapted from `fundedGlobal21` (Uniform2754FinalGlobal21); changes: only these two steps are kept; `global`, `ideal ≤ E observedWin` are not used (`ideal` is stated against `amount`).
Open inputs: `okRun` [status (b): `LocalMatches z k` for the candidate service, from the installed-service data, not on this chain], `ideal` [(c): it is the 2,754 coupling `ideal <= E observedWin` combined with `observedWin` = the P-line `amount`], `prior`, `matchKeys`, `trees`.
Remaining after this module: `loss` (2,754: `GlobalHolds`, CandidateSecure 53; `global : E keys observedWin <= E keys globalPay + (Q-2)*perAction`, a coupling input of the whole statement: with `gap := observedWin - globalPay` it gives `loss`), and `short`, `weak`:
the 2,754 top does NOT supply them as hypotheses, it derives them inside `fundedGlobal21` from `strongSchedule fit` / `weakSchedule fit` and the ledger-fit (`replayFits ...`) feeding `mixed_horizon`; on the P line they follow from `c.main`/`c.rare` of `comparison_of_recordsP` and
`Uniform2752FinalPSchedule.strongSchedule/weakSchedule` (on main), a separate module.
Joint satisfiability: not claimed.
-/
set_option autoImplicit false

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

open Reentry.Ordinary2754.Triple.Seam.PhysicalSum

open _root_.Alias29.Contest
open _root_.Alias29.U2754.Images.Kept (Service LocalMatches service engine programs)
open _root_.Alias29.U2754.Images.Bank (book)
open _root_.Alias29.Images.Tree (seed128)
variable (z : Service) (opponent : Adversary _root_.Alias29.U2754.Images.Kept.size)

variable {D : Finset Query}

theorem law_of_seeds (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g) : Laws keys fail :=
  _root_.Alias29.Shortage.Keys.laws prior fail g matchKeys trees

theorem top_of_experiment (amount : K → ℝ≥0∞)
    (okRun : ∀ k, LocalMatches z k)
    (ideal : expectedValue ($ᵗ SecretKey : ProbComp SecretKey)
      (fun k => (runPackets Q z opponent k).ideal) ≤ expectedValue keys amount) :
    Pr[InstallGame.wins Q | experiment (candidateRun z) opponent] ≤
      ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) * expectedValue keys amount :=
  (experimentBound z (candidateRun z) opponent Q (runDomain z opponent)
    subset_union_left seed128 okRun subset_union_right).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ideal bot_le))

#print axioms law_of_seeds
#print axioms top_of_experiment
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
