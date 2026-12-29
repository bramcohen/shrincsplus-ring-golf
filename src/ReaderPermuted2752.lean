import ReaderInitialLaw2752
import ReaderExchangeLaw2752
import HonestTopBudget

/-! ReaderTop2752 §2. On a replicated population it suffices to give
an injective reindexing. The adaptive free-word exchange is one such map. -/
namespace Uniform2752.Machine
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open ShrincsGolfCandidate.CodeW (umean_equiv)
open Short2755.Windows (biasFactor)
open Short2755.Primary.RootGame.Alias29.External.InstallGame (domain)
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 512
set_option autoImplicit false

/-- In particular, present the replica index as a family of preparation fibres. -/
def Replica.reindex {A Ω : Type} [Fintype Ω] [Nonempty Ω] {p : ProbComp A}
    (r : Replica p) (e : Ω ≃ r.I) : Replica p where
  I := Ω
  out := fun x => r.out (e x)
  mean := by
    intro f hf
    rw [r.mean f hf, ← umean_equiv e (fun i => f (r.out i))]

theorem reader_issue_budget :
    (717 : ENNReal) / 2^142 + 2^256 * (1 / 2^395) ≤ FAILURE := by
  rw [Submission.top_search_frames]
  have h := ENNReal.ofReal_le_ofReal (show (725 : ℝ) / 16384 ≤ 1 by norm_num)
  have small : (725 : ENNReal) / 16384 ≤ 1 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)] at h
    simpa using h
  exact (mul_le_mul_left small FAILURE).trans_eq (one_mul FAILURE)

/-- The concrete deletion allowance and the normalized sum for ReaderPath.
The permutation may act differently at each key. -/
theorem installedWin_permuted (s : Submission) (adv : Adversary s.sizes)
    (Q : ℕ) (D : Finset Query)
    (ok : domain (machinePrograms s) adv ⊆ D)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (lost : SecretKey → OracleComp HashSpec Bool)
    (coverLost : ∀ sk, footprint (liftM (lost sk) : OracleComp World Bool) ⊆ D)
    (covers : ∀ sk m, footprint (liftM (lossAndSign s lost sk m) : OracleComp World _) ⊆ D)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ 717 / 2^142)
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2.output = none |
      withRandomOracle (lossAndSign s lost sk m)] ≤ 1 / 2^395)
    (r : Replica (readerBaseDraw s adv D))
    (e : ReaderPopulation r.I → ReaderPopulation r.I) (inj : Function.Injective e) :
    Pr[fun t => t.1 = true ∧ t.2 ≤ Q | s.securityExperiment adv] ≤
      FAILURE + ENNReal.ofReal (biasFactor : ℝ) *
        ENNReal.ofReal (((∑ ω, ∑ a, ∑ b, readerIndicator s adv Q lost
          (fun z => readerInitial s adv D σ sites r (e z)) ω a b) /
          ((Fintype.card r.I : ℚ) * (2^128 * 2^128)) : ℚ) : ℝ) :=
  installedWin2752 s adv Q D ok σ sites lost coverLost covers _ _ key tail
    reader_issue_budget (fun z => readerInitial s adv D σ sites r (e z))
    ((readerInitial_law s adv D σ sites r).trans
      (uniform_reindex (readerInitial s adv D σ sites r) e inj).symm)

#print axioms Replica.reindex
#print axioms reader_issue_budget
#print axioms installedWin_permuted
end
end Uniform2752.Machine
